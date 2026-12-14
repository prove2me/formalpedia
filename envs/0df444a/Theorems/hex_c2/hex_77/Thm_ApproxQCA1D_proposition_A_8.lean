-- Prove2me | Theorems.hex_c2.hex_77.Thm_ApproxQCA1D_proposition_A_8
-- name    : ApproxQCA1D.proposition_A_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:11.440761+00:00
-- url     : https://prove2.me/theorems/c27718f7-9549-5fe9-9575-75e1897af2d2
-- title:
--   Proposition A.8 — a unitary near a subalgebra is near a unitary of the subalgebra
-- statement:
--   Let $B\subseteq A$ be unital finite-dimensional C\*-algebras ($B$ a unital $*$-subalgebra of $A$), let $u\in A$ be unitary, $\delta\ge0$, and suppose $u\in_\delta B$. Then:
--   1. if $(2+\delta)\delta<\tfrac12$, there is a unitary $v\in B$ with $\|u-v\|\le(5+2\delta)\delta$;
--   2. if $\delta\le\tfrac18$, there is a unitary $v\in B$ with $\|u-v\|\le6\delta$.
--
--   It is used to replace approximately local unitaries by exactly local ones.
--
--   Differences from the source:
--   - encoding: u ∈_δ B with δ a tolerance (Section 4: ε > 0) → hypothesis 0 ≤ δ; reason: excludes only negative δ, for which u ∈_δ B is unsatisfiable in a nonzero algebra
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 18, Proposition A.8

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg

namespace ApproxQCA1D

/-- Proposition A.8 (arXiv:2603.08702v1, p. 18). Let `B ⊆ A` be unital finite-dimensional
C*-algebras and `u ∈ A` a unitary with `u ∈_δ B`. If `(2 + δ) δ < 1/2`, some unitary `v ∈ B`
has `‖u - v‖ ≤ (5 + 2δ) δ`; if `δ ≤ 1/8`, some unitary `v ∈ B` has `‖u - v‖ ≤ 6δ`. -/
theorem proposition_A_8 {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (B : StarSubalgebra ℂ A) (u : A) (hu : u ∈ unitary A) (δ : ℝ) (hδ : 0 ≤ δ)
    (huB : NearMem u (B : Set A) δ) :
    ((2 + δ) * δ < 1 / 2 → ∃ v ∈ unitary A, v ∈ B ∧ ‖u - v‖ ≤ (5 + 2 * δ) * δ) ∧
      (δ ≤ 1 / 8 → ∃ v ∈ unitary A, v ∈ B ∧ ‖u - v‖ ≤ 6 * δ) := by sorry

end ApproxQCA1D
