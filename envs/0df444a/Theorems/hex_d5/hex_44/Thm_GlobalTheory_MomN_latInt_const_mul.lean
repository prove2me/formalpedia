-- Prove2me | Theorems.hex_d5.hex_44.Thm_GlobalTheory_MomN_latInt_const_mul
-- name    : GlobalTheory.MomN.latInt_const_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:46.124068+00:00
-- url     : https://prove2.me/theorems/d5441388-4bce-42a2-9fc8-5d8319214716
-- title:
--   Mom N: lat Int const mul
-- statement:
--   The Mom N construction uses the lat Int const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeJetsAreBoundedMomentsProdAndSum.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeJetsAreBoundedMomentsProdAndSum.lean#L71-L74

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureMStatement
import Definitions.hex_e0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMulStatement
import Definitions.hex_92.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsProdAndSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN
open GlobalTheory.MomOne
variable {q : ℕ} [Fact q.Prime]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomN.latInt_const_mul (ι : ℂ ≃+* ℂ_[q]) (ω : ℂ_[q]) (Λ : AddSubgroup V) {c : ℂ} {G : V → ℂ}
    (hG : ContDiff ℂ ⊤ G) (hc : ‖ι c‖ ≤ 1) (mG : LatInt ι ω Λ G) :
    LatInt ι ω Λ (fun z => c * G z) := by sorry
