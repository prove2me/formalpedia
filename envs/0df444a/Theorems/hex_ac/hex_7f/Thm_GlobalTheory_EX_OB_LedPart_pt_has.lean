-- Prove2me | Theorems.hex_ac.hex_7f.Thm_GlobalTheory_EX_OB_LedPart_pt_has
-- name    : GlobalTheory.EX.OB.LedPart.pt_has
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:30.086266+00:00
-- url     : https://prove2.me/theorems/ac7ff8eb-9949-5cd3-a13f-626a6f2292b3
-- title:
--   Led Part: pt has
-- statement:
--   The Led Part construction uses the pt has property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/SetUnipotentTranslate.lean#L415-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/SetUnipotentTranslate.lean#L415-L417

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHcParamOfCode
import Definitions.hex_7f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MPowFiveMulFMulLLe
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_06.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsWeightsInWindows
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.OB
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.Mem NumberField
open GlobalTheory.EX.OB.LedPart
variable {C : FC} {D : D7} {Y : Lay D} (p : LedPart C Y)

theorem GlobalTheory.EX.OB.LedPart.pt_has {s : Scale} {cD : ℝ} {Q : PtProp} (hR : RecOK s C cD D) (hT : LocalQuadraticParts.TWAt D Y.nch Y.xd) (h0 : DC.GlobalTwistingFacts p.L)
    (hQ : p.pt.Has Q) : p.pt.Has (DC.withObj Q) := by sorry
