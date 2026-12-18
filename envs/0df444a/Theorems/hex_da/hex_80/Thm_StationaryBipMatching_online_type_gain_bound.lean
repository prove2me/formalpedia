-- Prove2me | Theorems.hex_da.hex_80.Thm_StationaryBipMatching_online_type_gain_bound
-- name    : StationaryBipMatching.online_type_gain_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:03.856502+00:00
-- url     : https://prove2.me/theorems/da8025d0-d4c4-595e-9bf5-1f23e2d438aa
-- title:
--   Baseline independent-queue reward for each online type
-- statement:
--   For each online type $j$, Algorithm 1 in the stationary independent queues satisfies
--   $$\mathrm{ALG}_j\ge(1-1/e)\sum_i r_{ij}x_{ij}.$$
--   This is the typewise reward estimate obtained by integrating the pivotal-sampling tail under the product Poisson law.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Section 2.3, p. 9, integration of the reward tail and definition of ALG_j.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.online_type_gain_bound {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x)
    (j : Fin k) : ENNReal.ofReal ((1 - 1 / Real.exp 1) * M.lpGainSet x {j}) ≤ M.algJ x j := by sorry
