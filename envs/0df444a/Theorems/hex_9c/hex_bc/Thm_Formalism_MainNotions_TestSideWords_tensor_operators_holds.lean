-- Prove2me | Theorems.hex_9c.hex_bc.Thm_Formalism_MainNotions_TestSideWords_tensor_operators_holds
-- name    : Formalism.MainNotions.TestSideWords.tensor_operators_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:47:21.813033+00:00
-- url     : https://prove2.me/theorems/9cbc867d-29d0-55af-ab35-17c90b078c91
-- title:
--   Test Side Words: tensor operators holds
-- statement:
--   The Test Side Words construction uses the tensor operators holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/OperatorWeightBoundHolds.lean#L84-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/OperatorWeightBoundHolds.lean#L84-L84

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

theorem Formalism.MainNotions.TestSideWords.tensor_operators_holds : Formalism.MainNotions.TestSideCounting.TenOp := by sorry
