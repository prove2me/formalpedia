-- Prove2me | Theorems.hex_c1.hex_64.Thm_SwitchbackFLD_geometric_horizon_limit
-- name    : SwitchbackFLD.geometric_horizon_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:03:04.026957+00:00
-- url     : https://prove2.me/theorems/c164a0fa-4816-54c7-ab06-4a73d2ef341f
-- title:
--   A convergent horizon statistic has the same geometric-horizon limit
-- statement:
--   If $a_k\to L$ as $k\to\infty$, then
--   $$
--   \lim_{\delta\downarrow0}\sum_{k\ge0}\delta(1-\delta)^k a_k=L.
--   $$
--
--   In the switchback experiment $a_k$ can represent an expected statistic conditional on a horizon of $k+1$ periods.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix C.2 p. 36 following (34), and D.1 p. 40.

import Mathlib
open Filter Topology

theorem SwitchbackFLD.geometric_horizon_limit (a : ℕ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun d : ℝ => ∑' k : ℕ, d * (1-d)^k * a k) (𝓝[>] 0) (𝓝 L) := by sorry
