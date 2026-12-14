-- Prove2me | Theorems.hex_4e.hex_32.Thm_KissingNumber_NegativeGraph_common_negative_neighbors_project
-- name    : KissingNumber.NegativeGraph.common_negative_neighbors_project
-- status  : Proved
-- author  : @studer
-- created : 2026-12-14T19:33:58.091234+00:00
-- url     : https://prove2.me/theorems/4e325a5a-8bd8-50b8-82fa-2a641e4a781a
-- title:
--   Projecting common negative neighbors from dimension five to three
-- statement:
--   Let $p,q$ be unit vectors in $\mathbb R^5$ with $-1<\langle p,q\rangle\le 1/2$. Suppose $x_0,\ldots,x_{N-1}$ form a kissing configuration with $N\ge2$ and satisfy $\langle x_i,p\rangle<-1/2$ and $\langle x_i,q\rangle<-1/2$ for every $i$. Then there are $N$ unit vectors $y_i$ in $\mathbb R^3$ satisfying
--
--   $$
--   \langle y_i,y_j\rangle\le \frac14 \qquad (i\ne j).
--   $$
--
--   This lets a spherical-code bound in dimension three constrain a common neighborhood in the negative-edge graph of a five-dimensional kissing configuration.
-- source:
--   Original supporting lemma for the Prove2Me dimension-five kissing number project. https://prove2.me/theorems/d0c2e77c-119b-44ea-8bc9-e0d35d82b7a1

import Definitions.hex_77.hex_0a.Def_KissingNumber
open scoped BigOperators InnerProductSpace

theorem KissingNumber.NegativeGraph.common_negative_neighbors_project {N : ℕ} (hN : 2 ≤ N)
    (p q : KissingNumber.Ambient 5) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < ⟪p,q⟫_ℝ) (hhi : ⟪p,q⟫_ℝ ≤ 1/2)
    (x : Fin N → KissingNumber.Ambient 5)
    (hxNorm : ∀ i, ‖x i‖ = 1)
    (hxSep : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ ≤ 1/2)
    (hx : ∀ i, ⟪x i,p⟫_ℝ < -1/2 ∧ ⟪x i,q⟫_ℝ < -1/2) :
    ∃ y : Fin N → KissingNumber.Ambient 3, (∀ i, ‖y i‖ = 1) ∧
      ∀ i j, i ≠ j → ⟪y i,y j⟫_ℝ ≤ 1/4 := by sorry
