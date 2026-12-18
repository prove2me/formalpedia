-- Prove2me | Theorems.hex_d7.hex_95.Thm_StationaryBipMatching_empirical_online_balance
-- name    : StationaryBipMatching.empirical_online_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:14.815828+00:00
-- url     : https://prove2.me/theorems/d795dfc9-3d3e-5437-bd66-cbdcbd1f9bf3
-- title:
--   Online flow constraints and reward for finite-horizon empirical match rates
-- statement:
--   Fix an admissible policy and a positive horizon $T$ in a market with at least one type. Let $x_{ij}$ be the expected number of matches from offline type $i$ to online type $j$ by $T$, divided by $T$. Put $x_{i,a}=\lambda_i-\sum_jx_{ij}$. Then all these quantities are nonnegative,
--   $$x_{ij}/\gamma_j\le x_{i,a}/\mu_i,\qquad \mathbb E[\mathrm{reward}(T)]/T=\sum_{i,j}r_{ij}x_{ij}.$$
--
--   These are the flow constraints of the online LP apart from its subset availability bound. At finite horizons $x_{i,a}$ is residual arrival capacity, allowing for agents still present at $T$. This avoids assuming convergence of empirical rates for an arbitrary admissible policy.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix C.1, p. 29, construction for Claim 2.1, constraints (1), (3), (4) and the reward identity; finite-horizon capacity and arrival-compensation argument in the Prove2Me proof of DynStochMatching.Reward.theorem_2.

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP
import Definitions.hex_4a.hex_c5.Def_DynStochMatching_Reward_Counts

open StationaryBipMatching DynStochMatching.Reward MeasureTheory
open scoped ENNReal

theorem StationaryBipMatching.empirical_online_balance {m k : ℕ} (M : Market m k) (hn : 0 < m + k) (π : MatchingPolicy)
    (hπ : admissible M.toInstance π) (T : ℝ) (hT : 0<T) :
    ∃ x : LPSol m k,
      (∀ i j, x.edge i j = expectedMatchCount M.toInstance π (Fin.castAdd k i) (Fin.natAdd m j) T / T) ∧
      (∀ i, x.abandon i + ∑ j, x.edge i j = M.offRate i) ∧
      (∀ i j, 0 ≤ x.edge i j) ∧ (∀ i, 0 ≤ x.abandon i) ∧
      (∀ i j, x.edge i j / M.onRate j ≤ x.abandon i / M.patience i) ∧
      ((T⁻¹ : ℝ) : EReal) * expectedReward M.toInstance π T = (M.lpGain x : EReal) := by sorry
