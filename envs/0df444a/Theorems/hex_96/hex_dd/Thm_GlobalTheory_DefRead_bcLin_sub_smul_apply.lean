-- Prove2me | Theorems.hex_96.hex_dd.Thm_GlobalTheory_DefRead_bcLin_sub_smul_apply
-- name    : GlobalTheory.DefRead.bcLin_sub_smul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:19:09.60253+00:00
-- url     : https://prove2.me/theorems/96ddf396-5935-59fd-a359-561dfbfc1dcc
-- title:
--   Def Read: bc Lin sub smul apply
-- statement:
--   The Def Read construction uses the bc Lin sub smul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCharacterEigenspaceTwistedComplexificatio.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCharacterEigenspaceTwistedComplexificatio.lean#L10-L19

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_20.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamily
import Definitions.hex_8b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCharacterEigenspaceTwistedComplexificatio
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BadCount
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefRead

theorem GlobalTheory.DefRead.bcLin_sub_smul_apply {K W : Type} [Field K] [AddCommGroup W] [Module K W] (σ : K →+* ℂ)
    (f : W →ₗ[K] W) (a : K) (v : VC σ W) :
    bcLin σ (f - a • LinearMap.id) v = bcLin σ f v - σ a • v := by sorry
