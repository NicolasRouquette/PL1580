# `pl1580` — unascribed rational dimension exponents, in three strategies

A minimal reproduction of the subtlety discussed in
[physlib#1580](https://github.com/leanprover-community/physlib/issues/1580) and
[physlib#1579](https://github.com/leanprover-community/physlib/pull/1579).

**Standalone: no Physlib, no Mathlib, no network.** `Exponent` here is a wrapper over `Rat`
and a *distinct type* from it, as in physlib — so "an `Exponent` power" and "a rat power" are
genuinely different questions rather than the same one twice. A full build takes well under a
second.

```bash
lake build          # or: lake env lean Pl1580/Defaulting.lean
```

## The three questions it answers

Asked on [physlib#1580](https://github.com/leanprover-community/physlib/issues/1580):

- **Q1.** Is `d ^ (1/2)` treated as an `Exponent` power, a rat power, or a nat power?
- **Q2.** Is `d ^ 2` treated as an `Exponent` power, a rat power, or a nat power?
- **Q3.** Would a notation for exponent powers, e.g. `d ^ [1/2]`, be a better option?

All three competing `Pow` instances are present in each namespace — a `Nat` power (which a
`Monoid` supplies), a `Rat` power, and an `Exponent` power — so "which of the three" is a
question this repo can answer rather than assume.

## The three strategies

Everything lives in [`Pl1580/Defaulting.lean`](Pl1580/Defaulting.lean). The three namespaces
are identical except for the lines marked in each; each carries a docstring stating which
questions it addresses, what strategy it demonstrates, and its outcome.

| | **Q1** `d ^ (1/2)` | **Q2** `d ^ 2` | **Q3** `d ^[1/2]` |
|---|---|---|---|
| **`Toy1`** no defaulting | ❌ **nat** power → `d ^ 0` | nat power; `simp` closes it | — n/a: cannot rescue Q1 |
| **`Toy2`** `default_instance`, physlib master today | ✅ `Exponent` | ⚠️ `Exponent`; `simp` cannot close it | — premature: Q2 unresolved |
| **`Toy3`** `Toy2` + `epow_*` + notation | ✅ `Exponent` | ✅ `Exponent`; `simp` closes it | ✅ works, costs no new API |

The rat power is never selected for an unascribed literal under any of the three; it is
reached only by an explicit `q : Rat`. Checked in each namespace.

"`simp` closes it" is a claim about `simp`, so it is tested as one. Each such goal is
*also* true by `rfl`, so a bare `by simp` would prove nothing about the lemma. Each is paired
as `fail_if_success simp only []` then `simp only [<the lemma>]` — simp cannot reach the goal
on its own, and can with the lemma. `Toy2` states the negative the same way, with full `simp`.
So the repo stops building if any of these ceases to hold.

Q3 is addressed only in `Toy3`, deliberately: it is a question about *ergonomics*, and that
only becomes a meaningful choice once Q1 and Q2 are answered correctly. A notation is a new
syntactic form, so it cannot change what the existing spelling `d ^ (1/2)` already means.

### `Toy1`: why the `default_instance` is load-bearing

`Nat` division truncates, so `1/2 : Nat` is `0`. Without the defaulting, asking a
"length squared" for its square root silently yields a **dimensionless** quantity:

```lean
#eval (areaDim ^ (1/2)).length.toRat   -- 0   ← √(area) is DIMENSIONLESS, not a length

theorem half_is_zeroth (d : Dim Base) : d ^ (1/2) = d ^ (0 : Nat) := rfl
```

Removing the defaulting therefore does not merely swap one reasonable reading for another —
it reinstates the reported bug.

It is also why Q3 is not pursued here: a notation is a new syntactic form, so it cannot change
what the existing spelling `d ^ (1/2)` already means. It would sit alongside a still-broken
Q1. The spelling question belongs in `Toy3`, where Q1 and Q2 are right.

### `Toy2`: what the defaulting costs

Integer literals are `Exponent` powers here too, and the component lemmas match the `Nat`
power, so `simp` cannot close goals about `d ^ 2`. That failure is checked rather than
asserted — the `rfl` only discharges the example:

```lean
example (d : Dim Base) : (d ^ 2).length = d.length * (2 : Exponent) := by
  fail_if_success simp     -- `simp` genuinely makes no progress
  rfl
```

### `Toy3`: the proposed fix

Give the `Exponent` power the same components the `Nat` power has. The transfer lemma is
**generic in the basis `B`**, so any basis that names its projections can reuse it and a newly
written basis gets it for free:

```lean
theorem component_epow {B : Type} (component : Dim B → Exponent) (b : B)
    (h : ∀ d, d.exponent b = component d) (d : Dim B) (c : Exponent) :
    component (d ^ c) = component d * c
```

Only the per-component instantiations (`epow_length`, …) mention a concrete basis, and that
is unavoidable: a basis-generic lemma cannot know that a projection called `length` exists.
A basis with no named projections — physlib's `ISQDimensionBase` — needs nothing added,
since `epow_exponent` already covers it.

`Toy3` also carries an explicit spelling alongside the defaulting:

```lean
scoped notation:75 d " ^[" c "]" => (HPow.hPow d (c : Exponent))

example (d : Dim Base) : d ^[1/2] = d ^ (1/2 : Exponent) := rfl
```

Because it abbreviates the *existing* `Pow` rather than introducing a second function, it is
pure input sugar — it prints back as `d ^ (… : Exponent)` and the existing `simp` set fires
through it with nothing added.

Two things do **not** work, if the literal `d ^ [1/2]` spelling matters:

- `notation:75 d " ^ [" c "]"` is rejected with `invalid atom` — a notation token may not
  contain a space. The bracket has to be `^[`, unspaced.
- Routing it through a list literal, via `Pow (Dim B) (List Exponent)`, reintroduces this very
  issue one level down: the numeral *inside* the brackets defaults to `Nat`, so `[1/2]`
  elaborates as `[(1/2 : Nat)] = [0]`. It works only when ascribed,
  `d ^ ([1/2] : List Exponent)`, which defeats the purpose.

## Notes

- `Nat`, not `ℕ`: the `ℕ` notation comes from Mathlib. `autoImplicit` is **off** in
  `lakefile.toml`, because with it on, writing `ℕ` here does not error — it silently
  auto-binds `ℕ` as a fresh type variable, turning `instance : Pow (Dim B) ℕ` into a useless
  generic instance whose failure surfaces several declarations later.
- `decide` cannot evaluate concrete `Rat` arithmetic in core Lean: `Rat.mul` and `Rat.inv`
  are sealed against the kernel. That is precisely the reducibility problem physlib#1579 was
  opened to solve, and physlib's own `Exponent` does support `decide`. Nothing here uses
  `native_decide`, so every theorem depends only on `propext`, `Classical.choice`, and
  `Quot.sound`.
- Core Lean has no `Nat.cast_ofNat` simp lemma, so a couple of goals write the cast out as
  `((2 : Nat) : Exponent)` where in Mathlib `(2 : Exponent)` would do. Mathlib's absence is
  incidental to the point being made.

## Toolchain

`leanprover/lean4:v4.33.0`, matching physlib at the time of writing.
