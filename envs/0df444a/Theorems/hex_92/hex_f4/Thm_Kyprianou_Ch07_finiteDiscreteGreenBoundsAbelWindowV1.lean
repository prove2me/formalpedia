-- Prove2me | Theorems.hex_92.hex_f4.Thm_Kyprianou_Ch07_finiteDiscreteGreenBoundsAbelWindowV1
-- name    : Kyprianou.Ch07.finiteDiscreteGreenBoundsAbelWindowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:31:35.599008+00:00
-- url     : https://prove2.me/theorems/92f4d931-0a84-5fc6-869d-5a5121f7ea8b
-- title:
--   Kyprianou.Ch07.finiteDiscreteGreenBoundsAbelWindowV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.finiteDiscreteGreenBoundsAbelWindowV1 from oversized parent candidate 477529ccde6db01072baee0ba8639939eee1c5d03c7dee7b14dd6d1f47265b70.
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

theorem Kyprianou.Ch07.finiteDiscreteGreenBoundsAbelWindowV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hf : ∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) < ⊤)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C : ENNReal, C < ⊤ ∧
      ∀ r : ℝ, 1/2 ≤ r → r < 1 →
        (∫⁻ θ in Ioo (-δ) δ, ENNReal.ofReal (((1-(r:ℂ)*charFun M θ)⁻¹).re)) ≤ C := by sorry
