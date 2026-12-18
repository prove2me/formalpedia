-- Prove2me | Theorems.hex_65.hex_d1.Thm_ScreeningTollsDamages_proposition_2
-- name    : ScreeningTollsDamages.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:17.430232+00:00
-- url     : https://prove2.me/theorems/65d12b1a-2a6a-5afd-b033-189fd9750f16
-- title:
--   Proposition 2 — cutoffs and a boundary characterize good choices; $U_A = U_B\circ z$ on the boundary (corrected: item 1 needs zero-utility types to abstain)
-- statement:
--   Let $F$ be a nonatomic type distribution on $[0,1]^2$ and $(c,x,y)$ a mechanism satisfying (IC) and (IR) that allocates positive masses of both goods. Then there is a boundary $z : [\underline a, \bar a] \to [\underline b, \bar b]$ of the mechanism, starting at its participation cutoffs, such that: (1) types $(a,b) < (\underline a, \underline b)$ get utility $0$, and they get neither good whenever every type with utility $0$ abstains; (2) types with $a > \underline a$, $b < \underline b$ get $A$, and types with $a < \underline a$, $b > \underline b$ get $B$; (3) types $(a,b) > (\underline a, \underline b)$ with $a \le \bar a$ get $A$ if $z(a) > b$ and $B$ if $z(a) < b$, and if $\bar a < 1$ every type with $a > \bar a$ gets $A$. Moreover $U_A(a) = U_B(z(a))$ for all $a \in [\underline a, \bar a]$ (1).
--
--   Differences from the source:
--   - correction: 1. Types (a,b) < (a̲,b̲) do not get either good (for every mechanism allocating positive masses of both goods) → item 1 states that these types get utility 0, and that they get no good under the premise that every type whose utility is 0 does not participate (this premise is part of item 1 only); reason: an indifferent type may be assigned a good: the menu {(A,1,1/2), (B,1,1/2), (A,0,0)} with the types in [0,1/2)² assigned (A,0,0) satisfies (IC) and (IR), allocates positive masses of both goods, has a̲ = b̲ = 1/2, and gives A to every type (a,b) < (1/2,1/2); the proof (C.2, 'hence every type chooses non-participation') breaks this tie in favour of the outside option; the other items concern strict preferences and are stated without the premise; excluded cases: for the no-good part of item 1 only, mechanisms that assign a good to a type with zero utility
--   - generalization: a (feasible) mechanism under F with full support on [0,1]² (Section 5, p. 10) → any well-formed mechanism satisfying (IC) and (IR) on [0,1]² under any nonatomic F; the supply constraints and full support are not assumed; reason: the argument (Appendix C) uses only (IC) and (IR) and the claim is pointwise in the types (Lemma 2: the layer-cake computation holds for every probability measure on [0,1]²); every feasible mechanism under a full-support F is such a mechanism
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Proposition 2, p. 11

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_bd.hex_1f.Def_ScreeningTollsDamages_IsBoundaryOf

open MeasureTheory

namespace ScreeningTollsDamages

open Mechanism

/-- **Proposition 2** (arXiv:2508.04456v6, Proposition 2, p. 11). Suppose the mechanism allocates
positive masses of both goods. Then agents' choices of goods are characterized by the
mechanism's participation cutoffs `a̲, b̲` and a boundary `z : [a̲, ā] → [b̲, b̄]`:
1. types `(a, b) < (a̲, b̲)` do not get either good;
2. types with `a > a̲` and `b < b̲` get good `A`; types with `a < a̲` and `b > b̲` get good `B`;
3. types `(a, b) > (a̲, b̲)` with `a ≤ ā` get good `A` if `z(a) > b` and good `B` if `z(a) < b`;
   if `ā < 1`, types with `a > ā` get good `A`.
Moreover `U_A(a) = U_B(z(a))` for all `a ∈ [a̲, ā]` (1) (part of `IsBoundaryOf`).

**Formalization Note** (corrected) The mechanism is a well-formed (IC), (IR) direct mechanism
on `[0, 1]²` under a nonatomic `F` (full support and the supply constraints are not needed).
Item 1 is stated as: types `(a, b) < (a̲, b̲)` get utility `0`, and, when every type whose utility
is `0` (indifferent between participating and not) abstains, they get no good. The tie-breaking
premise applies to item 1 only. Without it item 1 fails: the menu
`{(A, 1, 1/2), (B, 1, 1/2), (A, 0, 0)}` with the types in `[0, 1/2)²` assigned `(A, 0, 0)` is
(IC) and (IR), allocates positive masses of both goods, has `a̲ = b̲ = 1/2`, and gives good `A`
to every type `(a, b) < (1/2, 1/2)`. -/
theorem proposition_2 (μ : Measure (ℝ × ℝ)) (hμ : IsTypeDist (typeSquare 1) μ) (M : Mechanism)
    (hWF : M.WellFormed (typeSquare 1)) (hIC : M.IsIC (typeSquare 1)) (hIR : M.IsIR (typeSquare 1))
    (hpos : PosMasses μ (typeSquare 1) M) :
    ∃ (ahi bhi : ℝ) (z : ℝ → ℝ), IsBoundaryOf M ahi bhi z ∧
      (∀ q ∈ typeSquare 1, q.1 < cutA M → q.2 < cutB M → M.util q q = 0) ∧
      ((∀ q ∈ typeSquare 1, M.util q q = 0 → M.good q = none) →
        ∀ q ∈ typeSquare 1, q.1 < cutA M → q.2 < cutB M → M.good q = none) ∧
      (∀ q ∈ typeSquare 1, cutA M < q.1 → q.2 < cutB M → M.good q = some Good.A) ∧
      (∀ q ∈ typeSquare 1, q.1 < cutA M → cutB M < q.2 → M.good q = some Good.B) ∧
      (∀ q ∈ typeSquare 1, cutA M < q.1 → cutB M < q.2 → q.1 ≤ ahi →
        (q.2 < z q.1 → M.good q = some Good.A) ∧ (z q.1 < q.2 → M.good q = some Good.B)) ∧
      (ahi < 1 → ∀ q ∈ typeSquare 1, ahi < q.1 → M.good q = some Good.A) := by sorry

end ScreeningTollsDamages
