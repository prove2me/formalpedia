-- Prove2me | Theorems.hex_d4.hex_2d.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_natCast_lt_infty
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.natCast_lt_infty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:36.316094+00:00
-- url     : https://prove2.me/theorems/d42de239-65f6-41e4-802e-8d6de8c1fafc
-- title:
--   Eisenstein Smoothness: nat Cast lt infty
-- statement:
--   The Eisenstein Smoothness construction uses the nat Cast lt infty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L18-L18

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

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.natCast_lt_infty (m : ℕ) : (m : WithTop ℕ∞) < ∞ := by sorry
