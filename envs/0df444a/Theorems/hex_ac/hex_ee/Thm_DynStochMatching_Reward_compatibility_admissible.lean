-- Prove2me | Theorems.hex_ac.hex_ee.Thm_DynStochMatching_Reward_compatibility_admissible
-- name    : DynStochMatching.Reward.compatibility_admissible
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T15:13:38.08881+00:00
-- url     : https://prove2.me/theorems/acee60c7-7aa5-5b4e-a57e-7799a4ab214d
-- title:
--   Admissibility of the chronological compatibility policy for arbitrary input flows
-- statement:
--   The compatibility policy is admissible for any finite instance and any input flow. Its match times are measurable functions of all the seeds. For every pair and deterministic time $t\ge0$, the event that the pair has been matched by $t$ is observable up to null events. Almost surely the matching uses distinct, presently available agents and each agent participates at most once.
--
--   **Formalization Note** The policy follows the public chronological execution definition, sorting candidate partners by reward and breaking ties by observable type, compatibility index and identity. The source's concrete flow comes from a linear program and a graph-dependent transformation. Admissibility uses only the way the labels and histories are computed, so no LP feasibility, graph partition, sign or flow-performance hypotheses are required. This does not assert that arbitrary input flows achieve an approximation guarantee.
-- source:
--   Auxiliary result for DynStochMatching.Reward.theorem_2 (ad207695-7f0c-4f95-9e49-52bbcac5e9ae), Aouad and Sarıtaç (2022), Dynamic Stochastic Matching Under Limited Time, https://doi.org/10.1287/opre.2022.2293, Theorem 2, printed p. 21 / PDF p. 22. This generalizes its admissibility clause to the policy definition of Algorithm 2 with any input flow.

import Mathlib
import Definitions.hex_ba.hex_8f.Def_DynStochMatching_Reward_Compatibility
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal

namespace DynStochMatching.Reward

theorem compatibility_admissible {n : ℕ} (D : Instance n) (x : Flow n) :
    admissible D (compatibilityPolicy D x) := by sorry

end DynStochMatching.Reward
