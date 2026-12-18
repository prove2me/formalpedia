-- Prove2me | Theorems.hex_ad.hex_e3.Thm_StationaryBipMatching_online_reward_tail_bound
-- name    : StationaryBipMatching.online_reward_tail_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:33:45.914854+00:00
-- url     : https://prove2.me/theorems/ade3eff9-fd83-5fa5-8b9a-c7084c3438bf
-- title:
--   Baseline reward-tail estimate under the online LP
-- statement:
--   For a feasible online LP solution $x$, online type $j$, and reward threshold $w$, write $H_w=\{i:r_{ij}\ge w\}$. With the independent stationary Poisson queues and proposal weights of Algorithm 1,
--   $$\mathbb E\min(1,R_j(w))\ge(1-1/e)\frac{\sum_{i\in H_w}x_{ij}}{\gamma_j}.$$
--
--   Integrating over positive reward thresholds gives the baseline approximation for the stationary independent queues.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Section 2.3, p. 9, derivation of the baseline bound following Fact 2.11.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.online_reward_tail_bound {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x)
    (j : Fin k) (w : ℝ) :
    (1 - 1 / Real.exp 1) * ((∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), x.edge i j) / M.onRate j)
      ≤ M.expMinR x j w := by sorry
