-- Prove2me | Theorems.hex_74.hex_6e.Thm_GlobalTheory_HoweLocal_Psi_psiAt_cont_norm_nontriv
-- name    : GlobalTheory.HoweLocal.Psi.psiAt_cont_norm_nontriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:29.97252+00:00
-- url     : https://prove2.me/theorems/746e3871-e9ab-5544-abeb-7baf16c2f63d
-- title:
--   Psi: psi At cont norm nontriv
-- statement:
--   The Psi construction uses the psi At cont norm nontriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAtContNormNontriv.lean#L12-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAtContNormNontriv.lean#L12-L47

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlace
import Definitions.hex_8f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAtContNormNontriv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.Psi

theorem GlobalTheory.HoweLocal.Psi.psiAt_cont_norm_nontriv : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ v : Pl F,
    Continuous (GlobalTheory.LatVac.psiAt ψ v) ∧ (∀ t, ‖GlobalTheory.LatVac.psiAt ψ v t‖ = 1) ∧ GlobalTheory.LatVac.psiAt ψ v ≠ 1 := by sorry
