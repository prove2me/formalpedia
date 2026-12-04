-- Prove2me | Theorems.hex_88.hex_ff.Thm_GlobalTheory_EX_DQ_weightAdmissible_smallShares_at_point
-- name    : GlobalTheory.EX.DQ.weightAdmissible_smallShares_at_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:33:24.260255+00:00
-- url     : https://prove2.me/theorems/88ff7d3f-a116-5e9c-993b-69ab3ff91fc3
-- title:
--   DQ: weight Admissible small Shares at point
-- statement:
--   The DQ construction uses the weight Admissible small Shares at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightAdmissibleSmallSharesAtPoint.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightAdmissibleSmallSharesAtPoint.lean#L23-L29

import Mathlib
import Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
import Definitions.hex_4b.hex_3c.Def_Formalism_SharpRestriction_Divisibility_SmallFirstModulusBelowScale
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PageDutiesOfClassSeven
import Definitions.hex_4f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightAdmissibleSmallSharesAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField

theorem GlobalTheory.EX.DQ.weightAdmissible_smallShares_at_point {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (h : AuxBlock8.admW D L X K) :
    ChW_at X K := by sorry
