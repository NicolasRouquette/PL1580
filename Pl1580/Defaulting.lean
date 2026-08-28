/-!
# Unascribed rational dimension exponents — three strategies

A minimal reproduction for
[physlib#1580](https://github.com/leanprover-community/physlib/issues/1580) and
[physlib#1579](https://github.com/leanprover-community/physlib/pull/1579). Standalone: no
Physlib, no Mathlib, no network.

## The three strategies

- `Toy1`: no defaulting.
- `Toy2`: `@[default_instance]` on the `Exponent` power, as physlib master has it.
- `Toy3`: `Toy2` plus the `epow_*` component lemmas, plus a notation.

The example below exercises the three ways to create `Pow` instances from these questions
as we would do in physlib but in a self-contained MRE:
- a `Nat` power
- a `Rat` power
- an `Exponent`


## The three questions this file answers

- **Q1.** Is `d ^ (1/2)` treated as an `Exponent` power, a rat power, or a nat power?
  - `Toy1`: a nat power. `Nat` division truncates, so this is `d ^ (0 : Nat)`.
  - `Toy2`: an `Exponent` power.
  - `Toy3`: an `Exponent` power.
- **Q2.** Is `d ^ 2` treated as an `Exponent` power, a rat power, or a nat power?
  - `Toy1`: a nat power. `npow_length` matches it, so `simp` closes goals about `d ^ 2`.
  - `Toy2`: an `Exponent` power. `npow_length` matches the nat power only, so `simp` cannot
    close those goals.
  - `Toy3`: an `Exponent` power. `epow_length` matches it, so `simp` closes them.
- **Q3.** Would a notation for exponent powers, e.g. `d ^ [1/2]`, be a better option?
  - `Toy1`: not applicable. A notation cannot repair Q1.
  - `Toy2`: premature. Q2 is unresolved.
  - `Toy3`: available, and it costs no new API.

The rat power is never selected for an unascribed literal under any of the three; it is
reached only by an explicit `q : Rat`. That is checked in each namespace.

Whether `simp` closes a goal is a claim about `simp`, so it is tested as one. Each such goal is
*also* true by `rfl`, so a bare `by simp` would prove nothing about the lemma. The pairing
used instead is `fail_if_success simp only []` followed by `simp only [<the lemma>]`: simp
cannot reach the goal on its own, because `Dim.length` is not reducible, and can with the
lemma. Toy2 states the negative the same way, so the file stops building if any of these
ceases to hold.

Q3 is a question of *ergonomics* that makes sense only when Q1 and Q2 are solved, which is only the case for `Toy3`.


## Notes

This MRE uses `Nat`, not `ℕ`: the `ℕ` notation is Mathlib's.
`autoImplicit` is off in `lakefile.toml`, because with it on, writing `ℕ` does not error:
it silently auto-binds a fresh type variable, turning `instance : Pow (Dim B) ℕ` into a useless generic instance.
-/

/-- A stand-in for physlib's `Exponent`: a wrapper over `ℚ`, and a *distinct type* from `ℚ`,
so that "an `Exponent` power" and "a rat power" are genuinely distinct. -/
structure Exponent where
  toRat : Rat
deriving DecidableEq, Repr

instance {n : Nat} : OfNat Exponent n := ⟨⟨(OfNat.ofNat n : Rat)⟩⟩
instance : Mul Exponent := ⟨fun a b => ⟨a.toRat * b.toRat⟩⟩
instance : Div Exponent := ⟨fun a b => ⟨a.toRat / b.toRat⟩⟩
instance : NatCast Exponent := ⟨fun n => ⟨(n : Rat)⟩⟩

/-- A concrete basis, used only where a *named* projection is needed. Everything else is generic in the basis. -/
inductive Base where
  | length
  | time
deriving DecidableEq, Repr

/-!
## Toy1 — no `default_instance`

**Addresses:** Q1, Q2.

**Strategy.** Add no defaulting, and let an unascribed numeral resolve the way Lean resolves
numerals by default. This is what physlib looked like when #1580 was filed, and it
is what removing the `default_instance` would return it to.

**TLDR.**
- **Q1 — nat power, and this is the bug.** `Nat` division truncates, so `1/2 : Nat` is `0`
  and `d ^ (1/2)` is `d ^ (0 : Nat)`. The square root of an area is a dimensionless
  quantity, with no error or warning.
- **Q2 — nat power.** Component lemmas stated about the nat power fire normally.
- **Q3 — not applicable.** Q1 is wrong here on technical grounds, and a notation cannot
  repair it; the spelling question is only worth asking once Q1 and Q2 are right. See Toy3.
-/

namespace Toy1

structure Dim (B : Type) where
  exponent : B → Exponent

instance {B : Type} : Pow (Dim B) Nat where
  pow d n := ⟨fun b => d.exponent b * (n : Exponent)⟩

instance {B : Type} : Pow (Dim B) Rat where
  pow d q := ⟨fun b => d.exponent b * ⟨q⟩⟩

instance {B : Type} : Pow (Dim B) Exponent where
  pow d c := ⟨fun b => d.exponent b * c⟩
--  ^^ no `@[default_instance]` — this is the only difference from Toy2

@[simp] theorem npow_exponent {B : Type} (d : Dim B) (n : Nat) (b : B) :
    (d ^ n).exponent b = d.exponent b * (n : Exponent) := rfl

@[simp] theorem epow_exponent {B : Type} (d : Dim B) (c : Exponent) (b : B) :
    (d ^ c).exponent b = d.exponent b * c := rfl

def Dim.length (d : Dim Base) : Exponent := d.exponent .length

@[simp] theorem npow_length (d : Dim Base) (n : Nat) :
    (d ^ n).length = d.length * (n : Exponent) := rfl

/-- A sample dimension: length exponent `2`, time exponent `0` — that is `L²`, the dimension
of an *area*. (A dimension, not a unit: `L²` is what m², ft² and acres all share.) Its square
root should be `L¹`, a plain length. -/
def areaDim : Dim Base := ⟨fun b => match b with | .length => 2 | .time => 0⟩

-- Q1: which power?
set_option pp.numericTypes true in
#check fun (d : Dim Base) => d ^ (1/2)
-- fun d => d ^ (1 / 2 : Nat) : Dim Base → Dim Base          ← nat power

/-- `Nat` division truncates: `1/2 : Nat` is `0`, so `d ^ (1/2)` is the zeroth power. -/
theorem half_is_zeroth (d : Dim Base) : d ^ (1/2) = d ^ (0 : Nat) := rfl

#eval (areaDim ^ (1/2)).length.toRat   -- 0   ← √(area) is dimensionless, not a length

/-- The same, checked for every `d`: the exponent actually used is `0`. -/
theorem sqrt_uses_zero_exponent (d : Dim Base) :
    (d ^ (1/2)).length = d.length * ((0 : Nat) : Exponent) := rfl

-- Q2: which power?
set_option pp.numericTypes true in
#check fun (d : Dim Base) => d ^ 2
-- fun d => d ^ (2 : Nat) : Dim Base → Dim Base              ← nat power

/-- Q2: `npow_length` matches the nat power, and closes the goal.
`simp only []` cannot close it and `simp only [npow_length]` can, so the lemma does the work,
not definitional unfolding. A bare `by simp` would not show that, since the goal is also true
by `rfl`.
(The cast is written out because core Lean has no `Nat.cast_ofNat` simp lemma; Mathlib does.) -/
example (d : Dim Base) : (d ^ 2).length = d.length * ((2 : Nat) : Exponent) := by
  fail_if_success simp only []
  simp only [npow_length]

-- the rat power is reached only by an explicit `q : Rat`, never by a literal
set_option pp.numericTypes true in
#check fun (d : Dim Base) (q : Rat) => d ^ q

end Toy1

/-!
## Toy2 — `default_instance`, as physlib master has it today

**Addresses:** Q1, Q2.

**Strategy.** Mark the `Exponent` power `@[default_instance 10000]`, so an unascribed numeral
defaults to `Exponent` instead of `Nat`. This is the fix that landed in #1579, and it is the
*only* line that differs from Toy1.

**TLDR.**
- **Q1 — `Exponent` power. Fixed.** `d ^ (1/2)` is a genuine one-half, and √(area) is a
  length. Toy1 shows this is not a free choice between two reasonable readings: removing the
  defaulting reinstates the bug.
- **Q2 — `Exponent` power too, and that has a cost.** Integer literals are `Exponent` powers
  here as well, and the component lemmas match the nat power, so `simp` cannot close goals
  about `d ^ 2`. Checked below with `fail_if_success`, so this file stops building if that
  ceases to hold.
- **Q3 — not applicable yet.** Q2 is still unresolved here, so the spelling question is
  premature. See Toy3.
-/

namespace Toy2

structure Dim (B : Type) where
  exponent : B → Exponent

instance {B : Type} : Pow (Dim B) Nat where
  pow d n := ⟨fun b => d.exponent b * (n : Exponent)⟩

instance {B : Type} : Pow (Dim B) Rat where
  pow d q := ⟨fun b => d.exponent b * ⟨q⟩⟩

@[default_instance 10000]
--  ^^ the only difference from Toy1
instance {B : Type} : Pow (Dim B) Exponent where
  pow d c := ⟨fun b => d.exponent b * c⟩

@[simp] theorem npow_exponent {B : Type} (d : Dim B) (n : Nat) (b : B) :
    (d ^ n).exponent b = d.exponent b * (n : Exponent) := rfl

@[simp] theorem epow_exponent {B : Type} (d : Dim B) (c : Exponent) (b : B) :
    (d ^ c).exponent b = d.exponent b * c := rfl

def Dim.length (d : Dim Base) : Exponent := d.exponent .length

@[simp] theorem npow_length (d : Dim Base) (n : Nat) :
    (d ^ n).length = d.length * (n : Exponent) := rfl

/-- See `Toy1.areaDim`. -/
def areaDim : Dim Base := ⟨fun b => match b with | .length => 2 | .time => 0⟩

-- Q1: which power?
set_option pp.numericTypes true in
#check fun (d : Dim Base) => d ^ (1/2)
-- fun d => d ^ (1 / 2 : Exponent) : Dim Base → Dim Base     ← Exponent power

#eval (areaDim ^ (1/2)).length.toRat   -- 1   ← √(area) is a length, as it should be

-- Q2: which power?
set_option pp.numericTypes true in
#check fun (d : Dim Base) => d ^ 2
-- fun d => d ^ (2 : Exponent) : Dim Base → Dim Base         ← Exponent power, not nat

/-- `d ^ 2` is an `Exponent` power, and the only component lemma here, `npow_length`, matches
the nat power. So `simp` cannot close this goal. That failure is the point of the example; the
`rfl` merely discharges it, and no lemma is needed for that. `fail_if_success` makes the
failure something this file checks rather than something a comment asserts. -/
example (d : Dim Base) : (d ^ 2).length = d.length * (2 : Exponent) := by
  fail_if_success simp
  rfl

set_option pp.numericTypes true in
#check fun (d : Dim Base) (q : Rat) => d ^ q

end Toy2

/-!
## Toy3 — `Toy2` plus the `epow_*` family, plus the notation

**Addresses:** Q1, Q2, Q3.

**Strategy.**
- Keep the defaulting (Toy1 shows it is load-bearing); and
- treat Q2 as what it is — a gap in the lemma API rather than a reason to pick a different default.
- Give the `Exponent` power the same component lemmas the nat power has, add a bridge for where the two meet; and
- offer the explicit spelling from Q3 alongside.

**TLDR.**
- **Q1 — `Exponent` power**, as in Toy2.
- **Q2 — `Exponent` power, and `epow_length` matches it**, on the integer literal and the
  fractional one alike. The transfer lemma is generic in the basis `B`, so any basis that
  names its projections reuses it and a newly written `DimensionBase` gets it for free.
- **Q3 — yes, and it costs no new API.** The notation abbreviates the *existing* `Pow` rather
  than introducing a second function, so it is pure input sugar: it prints back as
  `d ^ (… : Exponent)` and every lemma here already applies to it.
-/

namespace Toy3

structure Dim (B : Type) where
  exponent : B → Exponent

instance {B : Type} : Pow (Dim B) Nat where
  pow d n := ⟨fun b => d.exponent b * (n : Exponent)⟩

instance {B : Type} : Pow (Dim B) Rat where
  pow d q := ⟨fun b => d.exponent b * ⟨q⟩⟩

@[default_instance 10000]
instance {B : Type} : Pow (Dim B) Exponent where
  pow d c := ⟨fun b => d.exponent b * c⟩

@[simp] theorem npow_exponent {B : Type} (d : Dim B) (n : Nat) (b : B) :
    (d ^ n).exponent b = d.exponent b * (n : Exponent) := rfl

@[simp] theorem epow_exponent {B : Type} (d : Dim B) (c : Exponent) (b : B) :
    (d ^ c).exponent b = d.exponent b * c := rfl

def Dim.length (d : Dim Base) : Exponent := d.exponent .length

@[simp] theorem npow_length (d : Dim Base) (n : Nat) :
    (d ^ n).length = d.length * (n : Exponent) := rfl

/-- Transfer a power law along a named component of a basis. `h` says that `component` is the
`b`-th exponent; **any** basis that names its projections can reuse this. -/
theorem component_epow {B : Type} (component : Dim B → Exponent) (b : B)
    (h : ∀ d, d.exponent b = component d) (d : Dim B) (c : Exponent) :
    component (d ^ c) = component d * c := by
  calc
    component (d ^ c) = (d ^ c).exponent b := (h _).symm
    _ = d.exponent b * c := epow_exponent d c b
    _ = component d * c := congrArg (· * c) (h _)

theorem exponent_length (d : Dim Base) : d.exponent .length = d.length := rfl

/-- The missing lemma. One line per named component; a basis with no named projections —
physlib's `ISQDimensionBase` — needs nothing, since `epow_exponent` covers it. -/
@[simp] theorem epow_length (d : Dim Base) (c : Exponent) :
    (d ^ c).length = d.length * c :=
  component_epow Dim.length .length exponent_length d c

/-- A bridge for where the two powers meet. Deliberately not `@[simp]`. -/
theorem npow_eq_epow {B : Type} (d : Dim B) (n : Nat) : d ^ n = d ^ (n : Exponent) := rfl

/-- See `Toy1.areaDim`. -/
def areaDim : Dim Base := ⟨fun b => match b with | .length => 2 | .time => 0⟩

-- Q1 and Q2: unchanged from Toy2
set_option pp.numericTypes true in
#check fun (d : Dim Base) => d ^ (1/2)
-- fun d => d ^ (1 / 2 : Exponent) : Dim Base → Dim Base

#eval (areaDim ^ (1/2)).length.toRat   -- 1   ← √(area) is a length

/-- Q2 answered: `epow_length` closes the goal on the integer literal. Same test as in Toy1:
`simp only []` fails, `simp only [epow_length]` closes it. -/
example (d : Dim Base) : (d ^ 2).length = d.length * (2 : Exponent) := by
  fail_if_success simp only []
  simp only [epow_length]

/-- … and on the fractional one. -/
example (d : Dim Base) : (d ^ (1/2)).length = d.length * (1/2 : Exponent) := by
  fail_if_success simp only []
  simp only [epow_length]

/-! ### Q3: the explicit spelling, alongside the defaulting

The spelling has to be `^[` with no space. `notation:75 d " ^ [" c "]"` is rejected outright
(`invalid atom` — a notation token may not contain a space), and routing `d ^ [1/2]` through
a list literal does not work either: the numeral *inside* the brackets defaults to `Nat`, so
`[1/2]` becomes `[(1/2 : Nat)] = [0]`, which is this issue one level down. It works only when
ascribed, `d ^ ([1/2] : List Exponent)`, which defeats the purpose. -/

scoped notation:75 d " ^[" c "]" => (HPow.hPow d (c : Exponent))

/-- Identical to the plain form — not a competing term. -/
example (d : Dim Base) : d ^[1/2] = d ^ (1/2 : Exponent) := rfl

/-- And the existing `epow_length` fires through it, with nothing added. -/
example (d : Dim Base) : (d ^[1/2]).length = d.length * (1/2 : Exponent) := by
  fail_if_success simp only []
  simp only [epow_length]

#eval (areaDim ^[1/2]).length.toRat   -- 1   ← same answer through the explicit spelling

set_option pp.numericTypes true in
#check fun (d : Dim Base) (q : Rat) => d ^ q

end Toy3
