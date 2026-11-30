-- Prove2me | Theorems.hex_50.hex_a0.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_d10_const_mul
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DivId.d10_const_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:33:44.132034+00:00
-- url     : https://prove2.me/theorems/50a017fe-9208-4d8a-90cf-15c810f4c34f
-- title:
--   Div Id: d10 const mul
-- statement:
--   The Div Id construction uses the d10 const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L17-L21

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DivId

theorem GlobalTheory.TorsionForm.FlatAcyc.DivId.d10_const_mul {g : ℕ} (c : ℂ) {F : (Fin g → ℂ) → ℂ}
    {P : Fin g → ℂ} (hF : DifferentiableAt ℝ F P) (v : Fin g → ℂ) :
    d10 (fun Q => c * F Q) P v = c * d10 F P v := by sorry
