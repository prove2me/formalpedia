-- Prove2me | Theorems.hex_75.hex_6c.Thm_MainStatements_WeightKernel_PClosedGraph_summable_norm_lp
-- name    : MainStatements.WeightKernel.PClosedGraph.summable_norm_lp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:18:32.137396+00:00
-- url     : https://prove2.me/theorems/756c6bbd-6e6d-5b4d-bdc3-5246000274cb
-- title:
--   PClosed Graph: summable norm lp
-- statement:
--   The PClosed Graph construction uses the summable norm lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PClosedGraph.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PClosedGraph.lean#L12-L14

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Mathlib
import Definitions.hex_56.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PClosedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PClosedGraph
variable {Ω I : Type} [MeasurableSpace Ω] {m : Measure Ω} {u : I → Ω → ℂ}

theorem MainStatements.WeightKernel.PClosedGraph.summable_norm_lp (a : lp (fun _ : I => ℂ) 1) : Summable (fun i => ‖a i‖) := by sorry
