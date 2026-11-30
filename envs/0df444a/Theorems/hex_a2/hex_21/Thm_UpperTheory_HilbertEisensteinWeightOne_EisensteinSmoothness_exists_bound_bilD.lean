-- Prove2me | Theorems.hex_a2.hex_21.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_exists_bound_bilD
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.exists_bound_bilD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:30.734424+00:00
-- url     : https://prove2.me/theorems/a221a2a5-3252-4f3c-97e6-a3008f212c5f
-- title:
--   Eisenstein Smoothness: exists bound bil D
-- statement:
--   The Eisenstein Smoothness construction uses the exists bound bil D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L61-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L61-L95

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.exists_bound_bilD (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) {U : Set X} {c : ℝ} (hc : 0 < c)
    (hB : ∀ x ∈ U, ∀ v, c * ‖v‖ ≤ ‖B v x‖) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ v, ‖bilD Ψ B m v x‖ ≤ C * ((1 + ‖v‖) ^ k)⁻¹ := by sorry
