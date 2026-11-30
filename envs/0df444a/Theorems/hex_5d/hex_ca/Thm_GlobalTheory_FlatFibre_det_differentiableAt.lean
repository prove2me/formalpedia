-- Prove2me | Theorems.hex_5d.hex_ca.Thm_GlobalTheory_FlatFibre_det_differentiableAt
-- name    : GlobalTheory.FlatFibre.det_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:36.927877+00:00
-- url     : https://prove2.me/theorems/5dca1e8d-ea50-4efe-8303-842600c6c5cc
-- title:
--   Flat Fibre: det differentiable At
-- statement:
--   The Flat Fibre construction uses the det differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L12-L22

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

theorem GlobalTheory.FlatFibre.det_differentiableAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {M : F → Matrix (Fin n) (Fin n) ℝ} {x : F}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by sorry
