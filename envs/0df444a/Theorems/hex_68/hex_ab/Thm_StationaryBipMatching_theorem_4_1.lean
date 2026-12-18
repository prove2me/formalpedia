-- Prove2me | Theorems.hex_68.hex_ab.Thm_StationaryBipMatching_theorem_4_1
-- name    : StationaryBipMatching.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:24:01.50239+00:00
-- url     : https://prove2.me/theorems/68ab0b09-a381-55f5-98f9-3745e640e3e2
-- title:
--   Theorem 4.1 — polynomial-time (1 − 1/√e + δ)-competitive algorithm
-- statement:
--   There exist a universal constant $\delta>0$ and one polynomial-time algorithm for the online stationary matching problem whose policy is admissible and achieves expected average reward at least $(1-1/\sqrt e+\delta)\,\mathrm{OPT}_{\rm off}$ on every instance, $\mathrm{OPT}_{\rm off}$ being the optimal offline algorithm's long-run average reward.
--
--   Differences from the source:
--   - reading: "polynomial-time algorithm" (no computation model is fixed) → a real-RAM program (exact arithmetic, exp, a convex-optimisation oracle over a separation routine that must be a valid separation oracle) deciding each arrival within C·(m+k+#available+1)^d steps for every oracle, from the instance data, the arriving type, the types of the available nodes and uniform numbers (one persistent coin per available offline node, as Step 2 of Instance Transformation flips at each offline arrival, then fresh coins); reason: (TLPon) has exp coefficients and 2^|I| constraints and is solved through a separation oracle (Appendix C.2), i.e. in the Grötschel–Lovász–Schrijver oracle model
--   - reading: Gain(ALG) = liminf_t ALG[0,t]/t, "expected long-term average reward" → the published averageReward, liminf_t t⁻¹·E[reward on [0,t]]; reason: the paper calls the objective the expected long-term average reward
--   - reading: OPT_off, the optimal offline algorithm "that has exact knowledge about all arrival and departure times a priori" (not formally defined) → liminf_t t⁻¹·E[max reward on [0,t] of a matching feasible on the sample path (online nodes matched only at arrival to present offline nodes, no node twice)]; reason: the clairvoyant optimum per sample path, averaged as Gain is
--   - encoding: offline types I, online types J → Fin m and Fin k, embedded in the published Instance (m+k) with reward 0 within a side; reason: two online nodes are never present together; matching two offline nodes earns 0 and cannot raise a policy's reward, so OPT_on and Gain are unchanged
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Theorem 4.1, p. 25 (restated p. 43)

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Theorem 4.1** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Theorem 4.1, p. 25). There exists a polynomial-time algorithm
for the online stationary matching problem that achieves expected average reward at least a
`(1 − 1/√e + δ)`-factor of the optimal offline algorithm, for some universal constant `δ > 0`.

Formalization Note: as Theorem 1.1, against `OPT_off` (`Market.optOff`): the `liminf` of
`t⁻¹ E[max reward on [0,t]]` of a matching that knows the whole sample path, matches online nodes
only at their arrival to present offline nodes, and matches no node twice. -/
theorem theorem_4_1 : ∃ δ : ℝ, 0 < δ ∧ ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
    ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k),
      admissible M.toInstance (programPolicy O P [] M) ∧
      M.gain (programPolicy O P [] M) ≥
        ((1 - 1 / Real.sqrt (Real.exp 1) + δ : ℝ) : EReal) * M.optOff := by sorry

end StationaryBipMatching
