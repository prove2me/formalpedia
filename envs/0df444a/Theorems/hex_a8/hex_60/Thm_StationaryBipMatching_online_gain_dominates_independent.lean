-- Prove2me | Theorems.hex_a8.hex_60.Thm_StationaryBipMatching_online_gain_dominates_independent
-- name    : StationaryBipMatching.online_gain_dominates_independent
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:44.677745+00:00
-- url     : https://prove2.me/theorems/a860039d-c898-5ba6-9177-d9e26e1dfaa6
-- title:
--   Independent-queue reward lower bound for the actual online policy
-- statement:
--   Let $x$ be an optimal online LP solution and let $\mathrm{ALG}_j$ denote the stationary reward rate from type $j$ computed under the independent comparison queues. Algorithm 1 on the original market satisfies
--   $$\mathrm{Gain}(\mathrm{Algorithm\ 1}(x))\ge\sum_j\mathrm{ALG}_j.$$
--   This transfers stationary estimates on independent queues to the matching policy started from the empty market.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Section 2.1, p. 6, Lemma 2.4, and Section 2.3, pp. 7–9, Claim 2.6 and the summation of the typewise comparison.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.online_gain_dominates_independent {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x) :
    (∑ j, M.algJ x j).toEReal ≤ M.gain (M.alg1Policy x) := by sorry
