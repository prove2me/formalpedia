-- Prove2me | Theorems.hex_bc.hex_69.Thm_P2M_CompanionTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__8743be3858d3
-- name    : P2M_CompanionTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__8743be3858d3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:14:43.787986+00:00
-- url     : https://prove2.me/theorems/bc69430c-ec89-585d-a378-362ab8ceefa0
-- title:
--   P2 M Companion Theory Rg Bc B G3 Cls Norm P theta GL val  8743be3858d3: P2 M Companion Theory Rg Bc B G3 Cls Norm P theta GL val  8743be3858d3
-- statement:
--   The P2 M Companion Theory Rg Bc B G3 Cls Norm P theta GL val  8743be3858d3 construction uses the P2 M Companion Theory Rg Bc B G3 Cls Norm P theta GL val  8743be3858d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PClsNorm.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PClsNorm.lean#L11-L12

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDetUnitAndTwist
import Definitions.hex_d2.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsNorm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.ClsNormP

theorem P2M_CompanionTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__8743be3858d3 {k : Type} [CommRing k] (n : ℕ) (c : k →+* k) (g : GL (Fin n) k) :
    (thetaGL n c g).val = GlobalTheory.Tw.Phi n k * ((g⁻¹).val.map c)ᵀ * (GlobalTheory.Tw.Phi n k)ᵀ := by sorry

alias «CompanionTheory».«Rg».«BcB».«G3».«ClsNormP».«thetaGL_val'» := P2M_CompanionTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__8743be3858d3
