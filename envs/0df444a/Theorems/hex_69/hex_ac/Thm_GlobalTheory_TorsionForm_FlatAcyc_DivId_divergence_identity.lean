-- Prove2me | Theorems.hex_69.hex_ac.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_divergence_identity
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DivId.divergence_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:33:46.350287+00:00
-- url     : https://prove2.me/theorems/69ac8b32-5097-4aa7-ba0f-8be03b454bbf
-- title:
--   Div Id: divergence identity
-- statement:
--   The Div Id construction uses the divergence identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L44-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L44-L64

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

theorem GlobalTheory.TorsionForm.FlatAcyc.DivId.divergence_identity : ∀ {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (H : (Fin g → ℂ) → ℝ), ContDiff ℝ ∞ H → (∀ z, 0 < H z) → ∀ (u : (Fin g → ℂ) → ℂ), ContDiff ℝ ∞ u → ∀ z : Fin g → ℂ, ∑ a, d10 (fun z' => (H z' : ℂ) * starRingEnd ℂ (u z') * ∑ c, G a c * d01 u z' (ev c)) z (ev a) = (H z : ℂ) * starRingEnd ℂ (u z) * (∑ a, ∑ c, G a c * (d10 (fun z' => d01 u z' (ev c)) z (ev a) + d10 (fun z' => (Real.log (H z') : ℂ)) z (ev a) * d01 u z (ev c))) + (H z : ℂ) * ∑ a, ∑ c, G a c * (starRingEnd ℂ (d01 u z (ev a)) * d01 u z (ev c)) := by sorry
