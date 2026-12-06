-- Prove2me | Theorems.hex_93.hex_46.Thm_CompanionTheory_Rg_BcB_G3_ClsEqP_adj_span
-- name    : CompanionTheory.Rg.BcB.G3.ClsEqP.adj_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:12:17.806724+00:00
-- url     : https://prove2.me/theorems/9346350e-f3d1-5ee8-872e-af8fe4d1bad9
-- title:
--   Cls Eq P: adj span
-- statement:
--   The Cls Eq P construction uses the adj span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PClsEq.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PClsEq.lean#L53-L60

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_d2.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsNorm
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_00.hex_0b.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsEq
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
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.ClsEqP
variable {k : Type} [Field k] {n : ℕ} {B : Type} [CommRing B]

theorem CompanionTheory.Rg.BcB.G3.ClsEqP.adj_span {c : k →+* k} {δ : GL (Fin n) k} {s : k} {d : B} {ρ : B →+* Matrix (Fin n) (Fin n) k}
    (hF : IsFrame c δ s d ρ) (hcs : c s = -s) (u v : B) :
    δ.val * GlobalTheory.Tw.Phi n k * ((ρ u + s • ρ v).map c)ᵀ = (ρ u - s • ρ v) * (δ.val * GlobalTheory.Tw.Phi n k) := by sorry
