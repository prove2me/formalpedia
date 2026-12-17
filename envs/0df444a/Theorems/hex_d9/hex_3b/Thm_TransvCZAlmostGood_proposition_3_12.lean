-- Prove2me | Theorems.hex_d9.hex_3b.Thm_TransvCZAlmostGood_proposition_3_12
-- name    : TransvCZAlmostGood.proposition_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:17.692839+00:00
-- url     : https://prove2.me/theorems/d93bb799-4b2f-5c67-bfe7-67784524faaa
-- title:
--   Proposition 3.12 — the sheaf-valued approximate inverse is a chain map
-- statement:
--   Let $X$ be a finite regular cell complex, $A_\#$ an approximate inverse of $S_\#$ with coefficients $A_{\rho,\sigma}$, and $\mathcal F$ a sheaf on $X$. The sheaf-valued approximate inverse
--   $$A_\#:C_\bullet(\operatorname{sd}X,s^*\mathcal F)\to C_\bullet(X,\mathcal F),\qquad A_\#(\tilde x(\rho)\cdot\rho)=\sum_\sigma\mathcal F^T_{\sigma,s(\rho)}\tilde x(\rho)A_{\rho,\sigma}\cdot\sigma,$$
--   is a chain map: $\partial A_\#=A_\#\partial$.
--
--   Differences from the source:
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
--   - encoding: chains identified with cochains through a basis, F^T a transposed matrix → chains are dual vectors and F^T is the dual map; reason: basis-free form of the same identification (p. 6)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 3.12, eqs. (3.52)–(3.54), p. 15

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

namespace TransvCZAlmostGood

/-- Proposition 3.12: the sheaf-valued approximate inverse `A_#` of eq. (3.52) is a chain map. -/
theorem proposition_3_12 {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) {K : Type} [Field K] [Fintype K] [CharP K 2]
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A) (F : PSheaf K X) :
    boundary F ∘ₗ sheafApprox A F = sheafApprox A F ∘ₗ boundary (sdSheaf F) := by sorry

end TransvCZAlmostGood
