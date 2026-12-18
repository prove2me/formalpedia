-- Prove2me | Theorems.hex_be.hex_3a.Thm_StationaryBipMatching_claim_2_1
-- name    : StationaryBipMatching.claim_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:14.43072+00:00
-- url     : https://prove2.me/theorems/be3a8421-4b69-5f3d-8d39-33651656483b
-- title:
--   Claim 2.1 — (TLPon) upper-bounds the optimal online policy
-- statement:
--   Let $\mathrm{OPT}(\mathrm{TLPon})$ be the optimal value of (TLPon). Then $\mathrm{OPT}(\mathrm{TLPon})\ge\mathrm{OPT}_{\rm on}$, for every instance of online stationary bipartite matching.
--
--   Differences from the source:
--   - reading: OPT_on, "the solution of a dynamic program solving Bellman's equations" → the published optimalReward: supremum of averageReward over admissible (non-anticipating) policies; reason: the benchmark is the best online policy's value; attainment is not needed
--   - encoding: offline types I, online types J → Fin m and Fin k, embedded in the published Instance (m+k) with reward 0 within a side; reason: two online nodes are never present together; matching two offline nodes earns 0 and cannot raise a policy's reward, so OPT_on and Gain are unchanged
--   - encoding: real values OPT(TLPon), OPT_on → EReal suprema; reason: both suprema are finite here (the feasible set is nonempty and bounded; OPT_on ≤ Σ_j γ_j max_i r_{i,j}); EReal only avoids a junk value
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.1, p. 5

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Claim 2.1** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Claim 2.1, p. 5). Let `OPT(TLPon)` be the optimal value of
(TLPon). Then `OPT(TLPon) ≥ OPT_on`.

Formalization Note: `OPT_on` is the published `optimalReward` (supremum of the expected average
reward over admissible policies); `OPT(TLPon)` is the supremum of the objective over the
(TLPon)-feasible set, both in `EReal`. -/
theorem claim_2_1 {m k : ℕ} (M : Market m k) : M.optOn ≤ M.tlpOnValue := by sorry

end StationaryBipMatching
