-- Prove2me | Theorems.hex_b2.hex_5b.Thm_Kyprianou_Ch07_recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1
-- name    : Kyprianou.Ch07.recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:31:35.393263+00:00
-- url     : https://prove2.me/theorems/b25b477f-58c2-5cc6-8b01-eb102c1b9d2a
-- title:
--   Kyprianou.Ch07.recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1 from oversized parent candidate 477529ccde6db01072baee0ba8639939eee1c5d03c7dee7b14dd6d1f47265b70.
-- source:
--   candidate-decomposition:ec20f225-2d26-561c-ac11-4d4f34a1cf81:477529ccde6db01072baee0ba8639939eee1c5d03c7dee7b14dd6d1f47265b70

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (hn : M ≠ Measure.dirac 0)
    (hf : ¬ ∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) < ⊤)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ θ ∈ Ioo (-δ) δ, θ ≠ 0 → charFun M θ ≠ 1)
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) (hr' : Tendsto r atTop (𝓝 1)) :
    ∀ C : ℝ, ∃ y : ℝ, ∀ᶠ n in atTop, C <
      ∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*y))*((1-(r n:ℂ)*charFun M θ)⁻¹).re := by sorry
