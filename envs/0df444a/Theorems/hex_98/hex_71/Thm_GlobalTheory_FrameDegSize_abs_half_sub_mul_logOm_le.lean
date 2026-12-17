-- Prove2me | Theorems.hex_98.hex_71.Thm_GlobalTheory_FrameDegSize_abs_half_sub_mul_logOm_le
-- name    : GlobalTheory.FrameDegSize.abs_half_sub_mul_logOm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:50:52.778366+00:00
-- url     : https://prove2.me/theorems/987135d5-9a1a-5e56-9ec3-949ac0f16590
-- title:
--   Frame Deg Size: abs half sub mul log Om le
-- statement:
--   The Frame Deg Size construction uses the abs half sub mul log Om le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L82-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L82-L105

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize

theorem GlobalTheory.FrameDegSize.abs_half_sub_mul_logOm_le (D : Formalism.BasicNotions.D7) (p q : ℕ) :
    haveI : NeZero D.host.d := ⟨D.host.hyp.2.1.ne_zero⟩
    |((p : ℝ) - q) / 2 * (GlobalTheory.CM.logOm D.host.E (Formalism.BasicNotions.chiK D)).re| ≤
      7 * ((p : ℝ) + q) * (Real.log D.host.rdE + |Formalism.BasicNotions.dlogL D 1|) := by sorry
