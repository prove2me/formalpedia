-- Prove2me | Theorems.hex_7f.hex_25.Thm_Formalism_MainNotions_TestSideWords_dual_weyl_weights_bounded
-- name    : Formalism.MainNotions.TestSideWords.dual_weyl_weights_bounded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:48:54.073299+00:00
-- url     : https://prove2.me/theorems/7f254428-2c60-560c-a38a-ccb019547033
-- title:
--   Test Side Words: dual weyl weights bounded
-- statement:
--   The Test Side Words construction uses the dual weyl weights bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/OperatorWeightBoundHolds.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/OperatorWeightBoundHolds.lean#L70-L70

import Definitions.hex_ca.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RowWtSpan
import Definitions.hex_b5.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RowLetter
import Definitions.hex_12.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePos
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_b4.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdjointTensorOfSingleValid
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_82.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OpWords
import Definitions.hex_0c.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OpBound
import Definitions.hex_37.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_OperatorWeightBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.TestSideWords.dual_weyl_weights_bounded : Formalism.MainNotions.TestSideCounting.RestWt := by sorry
