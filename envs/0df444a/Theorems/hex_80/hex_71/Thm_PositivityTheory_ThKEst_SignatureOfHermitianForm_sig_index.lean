-- Prove2me | Theorems.hex_80.hex_71.Thm_PositivityTheory_ThKEst_SignatureOfHermitianForm_sig_index
-- name    : PositivityTheory.ThKEst.SignatureOfHermitianForm.sig_index
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:12:32.880807+00:00
-- url     : https://prove2.me/theorems/80710998-6f8d-51d9-9a21-fab99ce478e3
-- title:
--   Signature Of Hermitian Form: sig index
-- statement:
--   The Signature Of Hermitian Form construction uses the sig index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L44-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/BlockForm.lean#L44-L99

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_45.hex_e5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_BlockForm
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

theorem PositivityTheory.ThKEst.SignatureOfHermitianForm.sig_index {n r s k : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : HasSig M r s) (c : ℂ) (hc : c ≠ 0)
    (x y : Fin k → Fin n → ℂ) (hxx : ∀ i j, x i ⬝ᵥ M *ᵥ star (x j) = 0)
    (hxy : ∀ i j, x i ⬝ᵥ M *ᵥ star (y j) = if i = j then c else 0) : k ≤ min r s := by sorry
