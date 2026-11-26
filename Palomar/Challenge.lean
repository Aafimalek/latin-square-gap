module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The first sizes above the bound for maximal orthogonal partial Latin squares

A pair of orthogonal partial Latin squares of order `n` uses the same filled cells in two grids.
Each filled cell gives a *word* `w : Fin 4 → Fin n` (row, column, first symbol, second symbol).
The pair is Latin and orthogonal exactly when no two distinct words agree in two coordinates
(`LatinGap.Linear`). It is *maximal* when no further cell can be filled, i.e. every potential
word agrees with some existing word in two coordinates (`LatinGap.Saturated`). The number of
filled cells is `D.card`. For order `n = 3s` the known lower bound is `3s²` cells.

* `LatinGap.no_plus_one`: for `s ≥ 2`, no maximal pair of order `3s` has exactly `3s² + 1` cells.
* `LatinGap.classify_plus_two`: for `s ≥ 3`, a maximal pair of order `3s` with `3s² + 2` cells
  splits into three full frequency blocks with label frequencies `s - 1`, `s` and `s + 1`, and
  each word stays within one frequency class.
* `LatinGap.plus_two_of_full_blocks`: conversely, three such full blocks give a maximal pair
  with `3s² + 2` cells.

Here `freq D x` is the number of words containing the label `x = (coordinate, value)`, and
`FullFrequencyBlock D f` says that each coordinate has exactly `f` labels of frequency `f` and
that every two such labels in distinct coordinates occur together in a word. The definitions
are copied verbatim from the development `LatinGap.lean`.
-/

@[expose] public section

namespace LatinGap
open Finset
open scoped BigOperators

/-- The four coordinates are the row, column, and two entries. -/
abbrev Coord := Fin 4

/-- A label carries its coordinate as well as its value. -/
abbrev Label (n : ℕ) := Coord × Fin n

/-- A word represents one filled cell of the superimposed pair. -/
abbrev Word (n : ℕ) := Coord → Fin n

/-- A design is a finite collection of words of the same order. -/
abbrev Design (n : ℕ) := Finset (Word n)

variable {n : ℕ} {D : Design n}

/-- No two distinct words share the same pair of labels. -/
def Linear (D : Design n) : Prop :=
  ∀ ⦃u⦄, u ∈ D → ∀ ⦃v⦄, v ∈ D → ∀ ⦃i j : Coord⦄, i ≠ j →
    u i = v i → u j = v j → u = v

/-- A label pair is used when a word contains both labels in distinct coordinates. -/
def Used (D : Design n) (x y : Label n) : Prop :=
  x.1 ≠ y.1 ∧ ∃ w ∈ D, w x.1 = x.2 ∧ w y.1 = y.2

/-- Every potential word reuses a pair and therefore cannot be inserted. -/
def Saturated (D : Design n) : Prop :=
  ∀ w : Word n, ∃ i j, Used D (i, w i) (j, w j)

/-- The words containing a specified label. -/
def incident (D : Design n) (x : Label n) : Finset (Word n) :=
  D.filter fun w => w x.1 = x.2

/-- Number of words containing a specified label. -/
def freq (D : Design n) (x : Label n) : ℕ := (incident D x).card

/-- The labels of a specified frequency in one coordinate. -/
def frequencyLabels (D : Design n) (f : ℕ) (i : Coord) : Finset (Fin n) :=
  univ.filter fun a => freq D (i, a) = f

/-- A full block has exactly the specified number of labels in each
coordinate and uses every pair of its labels from distinct coordinates. -/
def FullFrequencyBlock (D : Design n) (f : ℕ) : Prop :=
  (∀ i, (frequencyLabels D f i).card = f) ∧
  ∀ {x y : Label n}, x.1 ≠ y.1 → freq D x = f → freq D y = f → Used D x y

/-- Lean verification of the one-cell gap for all orders \(3s\), \(s\ge2\). -/
theorem no_plus_one {s : ℕ} (hs : 2 ≤ s)
    (hD : Linear D) (hM : Saturated D) (hn : n = 3*s) :
    D.card ≠ 3*s^2+1 := by
  sorry

/-- A maximal design of size \(3s^2+2\) at order \(3s\) splits into three
full blocks. Each word stays within one frequency class, of size
\(s-1\), \(s\), or \(s+1\) in every coordinate. -/
theorem classify_plus_two {s : ℕ} (hs : 3 ≤ s)
    (hD : Linear D) (hM : Saturated D) (hn : n = 3*s) (hF : D.card = 3*s^2+2) :
    FullFrequencyBlock D (s-1) ∧ FullFrequencyBlock D s ∧
    FullFrequencyBlock D (s+1) ∧
    (∀ x : Label n, freq D x = s-1 ∨ freq D x = s ∨ freq D x = s+1) ∧
    (∀ w ∈ D, ∀ i j : Coord, freq D (i,w i) = freq D (j,w j)) := by
  sorry

/-- Three full blocks of the stated sizes give the converse. Pigeonhole
saturation uses four coordinates and three possible frequency classes. -/
theorem plus_two_of_full_blocks {s : ℕ} (hs : 3 ≤ s)
    (h1 : FullFrequencyBlock D (s-1)) (h2 : FullFrequencyBlock D s)
    (h3 : FullFrequencyBlock D (s+1))
    (hf : ∀ x : Label n, freq D x = s-1 ∨ freq D x = s ∨ freq D x = s+1) :
    Saturated D ∧ D.card = 3*s^2+2 := by
  sorry

end LatinGap
