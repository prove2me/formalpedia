-- Prove2me | Theorems.hex_57.hex_7b.Thm_StationaryBipMatching_poisson_two_weight_bound
-- name    : StationaryBipMatching.poisson_two_weight_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:37:42.66028+00:00
-- url     : https://prove2.me/theorems/577b8802-0a4c-5099-a3a1-eeb4c1185a5e
-- title:
--   Clipped Poisson mass with proposal weights rounded up
-- statement:
--   Let $N_i$ be independent Poisson variables with means $r_i$. Choose $0\le p_i\le c_i$ with $1/2\le c_i\le1$, and put $s_i=p_i r_i/c_i$. Then
--   $$\mathbb E\min\!\left(1,\sum_i p_iN_i\right)\ge 1-\left(1+\sum_i (1-c_i)s_i\right)e^{-\sum_i s_i}.$$
--
--   Choosing the rounded weights $1$ and $1-\varepsilon$ gives the two-class comparison used to improve the baseline when proposal probabilities on a group of edges stay away from one. The formula allows a separate rounded weight for each coordinate.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix D.1, pp. 33–35, proof of Observation 3.3 (the convex comparison and evaluation for the two weights), and Appendix E.3, Observation E.2.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.poisson_two_weight_bound {m : ℕ} (r : Fin m → ℝ≥0) (p c : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ c i) (hc : ∀ i, 1/2 ≤ c i ∧ c i ≤ 1) :
    let s := fun i => p i * r i / c i
    1 - (1 + ∑ i, (1-c i) * s i) * Real.exp (-(∑ i, s i)) ≤
      ∫ n : Fin m → ℕ, min 1 (∑ i, p i * (n i : ℝ)) ∂(Measure.pi fun i => poissonMeasure (r i)) := by sorry
