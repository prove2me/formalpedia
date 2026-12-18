-- Prove2me | Theorems.hex_c0.hex_35.Thm_StationaryBipMatching_independent_stationary
-- name    : StationaryBipMatching.independent_stationary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:16:37.7725+00:00
-- url     : https://prove2.me/theorems/c03590b6-4b81-5fe3-aa73-e27c48364938
-- title:
--   Stationarity of the independent product of Poisson queue lengths
-- statement:
--   Let $x$ be a feasible solution of the tightened online LP. Give queue $i$ arrivals at rate $\lambda_i$ and departures from state $n$ at rate $n(\mu_i+\sum_j\gamma_j p_{ij})$, with the proposal probabilities of Algorithm 1. The product distribution
--   $$\pi(q)=\prod_i\Pr\{\mathrm{Pois}(x_{i,a}/\mu_i)=q_i\}$$
--   satisfies global balance and has total mass one. This is the existence part of Corollary 2.7. Its rate calculation uses only LP feasibility.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Corollary 2.7 and its displayed rate calculation, p. 7, Definition 2.5; Claim A.6, p. 28.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory StationaryBipMatching

theorem StationaryBipMatching.independent_stationary {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.onFeasible x) :
    IsStationaryPMF (M.indSystem (M.pOn x))
        (fun q => ∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i}) := by sorry
