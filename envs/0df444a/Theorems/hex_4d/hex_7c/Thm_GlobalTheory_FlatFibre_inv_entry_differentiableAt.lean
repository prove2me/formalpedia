-- Prove2me | Theorems.hex_4d.hex_7c.Thm_GlobalTheory_FlatFibre_inv_entry_differentiableAt
-- name    : GlobalTheory.FlatFibre.inv_entry_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:52.748319+00:00
-- url     : https://prove2.me/theorems/4d7c838f-dc69-4170-851b-2d8eea6a3e9e
-- title:
--   Flat Fibre: inv entry differentiable At
-- statement:
--   The Flat Fibre construction uses the inv entry differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L24-L37

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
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
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.FlatFibre.inv_entry_differentiableAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {M : F → Matrix (Fin n) (Fin n) ℝ} {x : F}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (hdet : (M x).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ i j) x := by sorry
