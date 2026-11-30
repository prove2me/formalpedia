-- Prove2me | Theorems.hex_99.hex_72.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_bilD_eq
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.bilD_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:40.065641+00:00
-- url     : https://prove2.me/theorems/9972b153-eec4-4266-8223-f291440a3c98
-- title:
--   Eisenstein Smoothness: bil D eq
-- statement:
--   The Eisenstein Smoothness construction uses the bil D eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L30-L32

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

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.bilD_eq (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) (m : ℕ) (v : V) (x : X) :
    bilD Ψ B m v x = (iteratedFDeriv ℝ m Ψ (B v x)).compContinuousLinearMap fun _ => B v := by sorry
