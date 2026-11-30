-- Prove2me | Theorems.hex_a9.hex_17.Thm_GlobalTheory_TranslFlat_transl_holomorphic_preserves_flat_form
-- name    : GlobalTheory.TranslFlat.transl_holomorphic_preserves_flat_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:47.199556+00:00
-- url     : https://prove2.me/theorems/a917b8a2-a51b-4ad6-aecf-7113ad40fe45
-- title:
--   Transl Flat: transl holomorphic preserves flat form
-- statement:
--   The Transl Flat construction uses the transl holomorphic preserves flat form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L100-L104

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.TranslFlat.transl_holomorphic_preserves_flat_form : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ →
    ∀ x : Fl g, DifferentiableOn ℂ (transl τ x) (cov B g) ∧
      ∀ P ∈ cov B g, pull (transl τ x) (om0 τ) P = om0 τ P := by sorry
