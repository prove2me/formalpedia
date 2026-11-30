-- Prove2me | Theorems.hex_5a.hex_16.Thm_GlobalTheory_Bergman_finite_and_finrank_le_of_pointwise
-- name    : GlobalTheory.Bergman.finite_and_finrank_le_of_pointwise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:39.241323+00:00
-- url     : https://prove2.me/theorems/5a161904-3a99-42a1-a30b-35d76dae48b6
-- title:
--   Bergman: finite and finrank le of pointwise
-- statement:
--   The Bergman construction uses the finite and finrank le of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L303-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L303-L312

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.Bergman.finite_and_finrank_le_of_pointwise (p : X → V → ℝ)
    (hp : ∀ x, ∃ l : V →ₗ[ℂ] ℂ, ∀ f, p x f = ‖l f‖)
    (hmeas : ∀ f, AEStronglyMeasurable (fun x => p x f) μ)
    (hsep : ∀ f, (∀ x, p x f = 0) → f = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f x, p x f ^ 2 ≤ C * ∫ y, p y f ^ 2 ∂μ) :
    FiniteDimensional ℂ V ∧ (finrank ℂ V : ℝ) ≤ C := by sorry
