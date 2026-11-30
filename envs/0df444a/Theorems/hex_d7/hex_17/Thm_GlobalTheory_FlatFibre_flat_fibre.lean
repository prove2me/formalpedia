-- Prove2me | Theorems.hex_d7.hex_17.Thm_GlobalTheory_FlatFibre_flat_fibre
-- name    : GlobalTheory.FlatFibre.flat_fibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:57.04686+00:00
-- url     : https://prove2.me/theorems/d7171137-94a5-4074-b21c-d22daec2a351
-- title:
--   Flat Fibre: flat fibre
-- statement:
--   The Flat Fibre construction uses the flat fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L178-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L178-L196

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

theorem GlobalTheory.FlatFibre.flat_fibre {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} :
    IsPeriodMap B τ →
      (∀ P ∈ cov B g, ∀ v w : Fin g → ℂ, om0 τ P ![(0, v), (0, w)] = -(herm (τ P.1) v w).im) ∧
      (∀ P ∈ cov B g, ∀ v : Fin g → ℂ, v ≠ 0 → 0 < om0 τ P ![(0, v), (0, Complex.I • v)]) := by sorry
