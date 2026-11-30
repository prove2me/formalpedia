-- Prove2me | Theorems.hex_70.hex_e7.Thm_P2M_GlobalTheory_EX_rpow_mul_X__le_b_2bcd832e21ac
-- name    : P2M_GlobalTheory_EX_rpow_mul_X__le_b_2bcd832e21ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:10:18.628152+00:00
-- url     : https://prove2.me/theorems/70e73393-e045-5d22-a0f2-016891f429af
-- title:
--   P2 M Global Theory EX rpow mul X  le b 2bcd832e21ac: P2 M Global Theory EX rpow mul X  le b 2bcd832e21ac
-- statement:
--   The P2 M Global Theory EX rpow mul X  le b 2bcd832e21ac construction uses the P2 M Global Theory EX rpow mul X  le b 2bcd832e21ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceF.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceF.lean#L13-L32

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_6d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogAddRpowMulLogPowLeRpow
import Definitions.hex_55.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConstMulRpowMulLogPowLeRpow
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_fd.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSigGaps
import Definitions.hex_0b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem P2M_GlobalTheory_EX_rpow_mul_X__le_b_2bcd832e21ac (eps c : ℝ) (he : 0 < eps) : ∃ x0 : ℝ, ∀ s : Scale, s.eps = eps → x0 ≤ s.x →
    s.x ^ c * s.X' ≤ s.b ∧ s.x ^ 10 ≤ s.X' := by sorry

alias «GlobalTheory».«EX».«rpow_mul_X'_le_b» := P2M_GlobalTheory_EX_rpow_mul_X__le_b_2bcd832e21ac
