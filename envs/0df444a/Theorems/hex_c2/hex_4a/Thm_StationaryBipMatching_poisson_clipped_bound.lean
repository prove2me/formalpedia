-- Prove2me | Theorems.hex_c2.hex_4a.Thm_StationaryBipMatching_poisson_clipped_bound
-- name    : StationaryBipMatching.poisson_clipped_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:29.649959+00:00
-- url     : https://prove2.me/theorems/c24a9a64-c753-53b3-a7e3-a49e36c2f1a3
-- title:
--   Clipped sum of weighted independent Poisson counts
-- statement:
--   For independent Poisson variables $N_i$ with means $r_i$ and proposal probabilities $0\le p_i\le1$, the expected truncated total satisfies
--   $$\mathbb E\min\!\left(1,\sum_i p_i N_i\right)\ge1-\exp\!\left(-\sum_i p_i r_i\right).$$
--
--   Taking zero weights outside a reward threshold gives the tail estimate common to the online and offline stationary LP analyses.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Section 2.3, p. 9, display following Fact 2.11 and Appendix E.2, pp. 44–45, equations (57)–(58).

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.poisson_clipped_bound {m : ℕ} (r : Fin m → ℝ≥0) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    1 - Real.exp (-(∑ i, p i * r i)) ≤
      ∫ n : Fin m → ℕ, min 1 (∑ i, p i * (n i : ℝ)) ∂(Measure.pi fun i => poissonMeasure (r i)) := by sorry
