-- Prove2me | Theorems.hex_9b.hex_3e.Thm_GlobalTheory_FlatFibre_flat_differentiableAt
-- name    : GlobalTheory.FlatFibre.flat_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:01.293231+00:00
-- url     : https://prove2.me/theorems/9b3e2394-be1b-4348-b002-669de041c5dd
-- title:
--   Flat Fibre: flat differentiable At
-- statement:
--   The Flat Fibre construction uses the flat differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L39-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L39-L71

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

theorem GlobalTheory.FlatFibre.flat_differentiableAt {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) {P : Pt E g} (hP : P ∈ cov B g) :
    DifferentiableAt ℝ (flat τ) P := by sorry
