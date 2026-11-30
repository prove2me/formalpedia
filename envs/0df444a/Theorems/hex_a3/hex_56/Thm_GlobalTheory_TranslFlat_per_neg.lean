-- Prove2me | Theorems.hex_a3.hex_56.Thm_GlobalTheory_TranslFlat_per_neg
-- name    : GlobalTheory.TranslFlat.per_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:29:16.141187+00:00
-- url     : https://prove2.me/theorems/a356fe01-d5ba-482b-ac30-78765e02e90c
-- title:
--   Transl Flat: per neg
-- statement:
--   The Transl Flat construction uses the per neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L11-L12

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

theorem GlobalTheory.TranslFlat.per_neg (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) : per τ (-x) = - per τ x := by sorry
