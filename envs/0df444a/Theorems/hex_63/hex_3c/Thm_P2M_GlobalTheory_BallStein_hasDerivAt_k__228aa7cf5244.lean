-- Prove2me | Theorems.hex_63.hex_3c.Thm_P2M_GlobalTheory_BallStein_hasDerivAt_k__228aa7cf5244
-- name    : P2M_GlobalTheory_BallStein_hasDerivAt_k__228aa7cf5244
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:09.111233+00:00
-- url     : https://prove2.me/theorems/633c2859-b99f-5c2a-8673-1869e52e4278
-- title:
--   P2 M Global Theory Ball Stein has Deriv At k  228aa7cf5244: P2 M Global Theory Ball Stein has Deriv At k  228aa7cf5244
-- statement:
--   The P2 M Global Theory Ball Stein has Deriv At k  228aa7cf5244 construction uses the P2 M Global Theory Ball Stein has Deriv At k  228aa7cf5244 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallExistsEtaleSteinExhaustion.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallExistsEtaleSteinExhaustion.lean#L33-L41

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_dc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallExistsEtaleSteinExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.BallStein
variable {n : ℕ}

theorem P2M_GlobalTheory_BallStein_hasDerivAt_k__228aa7cf5244 (r t : ℝ) (ht : t < r ^ 2) :
    HasDerivAt (fun t : ℝ => ((r ^ 2 - t) ^ 2)⁻¹) (2 * (r ^ 2 - t) / ((r ^ 2 - t) ^ 2) ^ 2) t := by sorry

alias «GlobalTheory».«BallStein».«hasDerivAt_k'» := P2M_GlobalTheory_BallStein_hasDerivAt_k__228aa7cf5244
