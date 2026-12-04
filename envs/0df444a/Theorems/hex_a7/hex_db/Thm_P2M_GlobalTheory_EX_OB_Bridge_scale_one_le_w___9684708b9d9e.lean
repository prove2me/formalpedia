-- Prove2me | Theorems.hex_a7.hex_db.Thm_P2M_GlobalTheory_EX_OB_Bridge_scale_one_le_w___9684708b9d9e
-- name    : P2M_GlobalTheory_EX_OB_Bridge_scale_one_le_w___9684708b9d9e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:54.688897+00:00
-- url     : https://prove2.me/theorems/a7db5cae-3c7a-5676-99b5-41561c20590e
-- title:
--   P2 M Global Theory EX OB Bridge scale one le w   9684708b9d9e: P2 M Global Theory EX OB Bridge scale one le w   9684708b9d9e
-- statement:
--   The P2 M Global Theory EX OB Bridge scale one le w   9684708b9d9e construction uses the P2 M Global Theory EX OB Bridge scale one le w   9684708b9d9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ObjCOfRecExObjO.lean#L56-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ObjCOfRecExObjO.lean#L56-L75

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeCoprimeSmallConductor
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLevChOfLevelPrime
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_d5.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLedPart
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ObjCOfRecExObjO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.EX.OB.Bridge

theorem P2M_GlobalTheory_EX_OB_Bridge_scale_one_le_w___9684708b9d9e (eps : ℝ) (he : 0 < eps) : ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks),
    s.eps = eps → x0 ≤ s.x → RankVal s R → 1 ≤ s.w'' R.n := by sorry

alias «GlobalTheory».«EX».«OB».«Bridge».«scale_one_le_w''» := P2M_GlobalTheory_EX_OB_Bridge_scale_one_le_w___9684708b9d9e
