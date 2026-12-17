-- Prove2me | Theorems.hex_66.hex_bb.Thm_StationaryBipMatching_alg3_bound
-- name    : StationaryBipMatching.alg3_bound
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:30:55.896074+00:00
-- url     : https://prove2.me/theorems/66bb28f8-d5ba-54dc-921e-1c4e4b316f79
-- title:
--   (1 − 1/√e) bound for Algorithm 3 (Appendix E.2, unnumbered)
-- statement:
--   Algorithm 3, run with an optimal solution $x$ of (TLPoff), achieves a $(1-1/\sqrt e)$-competitive ratio to $\mathrm{OPT}(\mathrm{TLPoff})$: its expected average reward is at least $(1-1/\sqrt e)\sum_{i,j}r_{i,j}x_{i,j}$.
--
--   Differences from the source:
--   - reading: Gain(ALG) = liminf_t ALG[0,t]/t, "expected long-term average reward" → the published averageReward, liminf_t t⁻¹·E[reward on [0,t]]; reason: the paper calls the objective the expected long-term average reward
--   - reading: x, the optimal (TLPoff) solution Algorithm 3 solves for → any optimal (TLPoff) solution x passed as a hypothesis; reason: Algorithm 3 uses whichever optimal solution its LP solve returns
--   - reading: label present unmatched nodes in decreasing order of r_{i,j}; match to the type of the smallest-label proposer → ties broken by type index then arrival order; match to the smallest-label proposer itself; reason: the paper leaves ties unspecified; every tie rule gives the same reward
--   - encoding: offline types I, online types J → Fin m and Fin k, embedded in the published Instance (m+k) with reward 0 within a side; reason: two online nodes are never present together; matching two offline nodes earns 0 and cannot raise a policy's reward, so OPT_on and Gain are unchanged
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Appendix E.2, unnumbered bound, p. 45

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **The (1 − 1/√e) bound for Algorithm 3** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Appendix E.2, unnumbered, p. 45):
Algorithm 3 achieves a `(1 − 1/√e)`-competitive ratio to `OPT(TLPoff)`.

Formalization Note: the expected average reward of Algorithm 3 run with an optimal (TLPoff)
solution `x` is at least `(1 − 1/√e)·Σ_{i,j} r_{i,j} x_{i,j}`, which equals `OPT(TLPoff)`. -/
theorem alg3_bound {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPoffOptimal x) :
    M.gain (M.alg3Policy x) ≥
      (((1 - 1 / Real.sqrt (Real.exp 1)) * M.lpGain x : ℝ) : EReal) := by sorry

end StationaryBipMatching
