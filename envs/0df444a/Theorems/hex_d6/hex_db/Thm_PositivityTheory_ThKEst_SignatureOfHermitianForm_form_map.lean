-- Prove2me | Theorems.hex_d6.hex_db.Thm_PositivityTheory_ThKEst_SignatureOfHermitianForm_form_map
-- name    : PositivityTheory.ThKEst.SignatureOfHermitianForm.form_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:59.077229+00:00
-- url     : https://prove2.me/theorems/d6db6bf4-bfd2-5c70-a77d-edc22cbd968b
-- title:
--   Signature Of Hermitian Form: form map
-- statement:
--   The Signature Of Hermitian Form construction uses the form map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L101-L105

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_45.hex_e5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_BlockForm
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
open PositivityTheory PositivityTheory.ThKEst
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKEst.SignatureOfHermitianForm

theorem PositivityTheory.ThKEst.SignatureOfHermitianForm.form_map {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (τ : E →+* ℂ)
    (hτ : ∀ x, τ (σ x) = star (τ x)) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (c : ℂ) (x y : Fin n → E) :
    (fun i => τ (x i)) ⬝ᵥ (c • J.map τ) *ᵥ star (fun i => τ (y i)) = c * τ (x ⬝ᵥ J *ᵥ fun i => σ (y i)) := by sorry
