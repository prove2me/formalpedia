-- Prove2me | Theorems.hex_53.hex_26.Thm_KissingNumber_NegativeGraph_common_negative_neighbors_le_eight
-- name    : KissingNumber.NegativeGraph.common_negative_neighbors_le_eight
-- status  : Proved
-- author  : @studer
-- created : 2026-12-15T09:49:31.240485+00:00
-- url     : https://prove2.me/theorems/53263463-285a-5ccd-8369-a978e3b98cc3
-- title:
--   At most eight common negative neighbors in a five-dimensional kissing configuration
-- statement:
--   Let $p,q$ be unit vectors in $\mathbb R^5$ with $-1<\langle p,q\rangle\le 1/2$. Suppose $x_0,\ldots,x_{N-1}$ form a kissing configuration and satisfy $\langle x_i,p\rangle<-1/2$ and $\langle x_i,q\rangle<-1/2$ for every $i$. Then $N\le 8$.
-- source:
--   Dimension-five kissing number project. Uses the projection theorem https://prove2.me/theorems/4e325a5a-8bd8-50b8-82fa-2a641e4a781a and a cubic spherical code bound.

import Definitions.hex_77.hex_0a.Def_KissingNumber
open scoped BigOperators InnerProductSpace

theorem KissingNumber.NegativeGraph.common_negative_neighbors_le_eight {N : ℕ}
    (p q : KissingNumber.Ambient 5) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < ⟪p,q⟫_ℝ) (hhi : ⟪p,q⟫_ℝ ≤ 1/2)
    (x : Fin N → KissingNumber.Ambient 5)
    (hxNorm : ∀ i, ‖x i‖ = 1)
    (hxSep : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ ≤ 1/2)
    (hx : ∀ i, ⟪x i,p⟫_ℝ < -1/2 ∧ ⟪x i,q⟫_ℝ < -1/2) : N ≤ 8 := by sorry
