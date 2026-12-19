-- Prove2me | Theorems.hex_9c.hex_e7.Thm_MixedPB_greedy_cc_coverage_factor_decreases_to_one_sub_inv_e
-- name    : MixedPB.greedy_cc_coverage_factor_decreases_to_one_sub_inv_e
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:20:09.262387+00:00
-- url     : https://prove2.me/theorems/9ce7f89f-5656-577d-b713-66db6c030cc4
-- title:
--   The GreedyCC coverage factor $1-(1-1/k)^k$ decreases to $1-1/e$
-- statement:
--   The approximation factor of GreedyCC's coverage guarantee with $k$ unit-cost projects,
--
--   $$
--   f(k) = 1 - \Big(1 - \frac1k\Big)^k ,
--   $$
--
--   behaves as follows:
--
--   1. $f(k) \ge 1 - e^{-1}$ for every integer $k\ge 1$;
--   2. $f$ is non-increasing: $f(k+1)\le f(k)$ for every $k\ge1$;
--   3. $f(k)\to 1-e^{-1}$ as $k\to\infty$.
--
--   So $1-1/e\approx 0.632$ is the best constant that holds for all $k$. The tight instances for $k=2$ ([factor $3/4$](p2m:theorem/60338689-b6a9-5ca7-821a-df33ae70dec9)) and $k=3$ ([factor $19/27$](p2m:theorem/9e958a39-ad53-5be7-af8b-c9cb233f94cb)) are two points of a sequence that decreases to the $(1-1/e)$ bound. That bound holds by the [coverage approximation theorem](p2m:theorem/664b2389-8be8-529b-a3f6-826ea8225695) and its [mixed-rule version](p2m:theorem/092b8992-1640-5591-a255-886718f600cb).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (GreedyCC) and Appendix G.5 (representation measure); Nemhauser-Wolsey-Fisher (1978) greedy coverage factor 1-(1-1/k)^k >= 1-1/e

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open Filter Topology

namespace MixedPB

theorem greedy_cc_coverage_factor_decreases_to_one_sub_inv_e :
    (∀ k : ℕ, 1 ≤ k → 1 - Real.exp (-1) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k) ∧
    (∀ k : ℕ, 1 ≤ k →
      1 - (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k) ∧
    Tendsto (fun k : ℕ => 1 - (1 - 1 / (k : ℝ)) ^ k) atTop (𝓝 (1 - Real.exp (-1))) := by sorry

end MixedPB
