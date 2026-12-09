-- Prove2me | Theorems.hex_9b.hex_90.Thm_Noba2021_Bridges_cadlagStoppedObservable
-- name    : Noba2021.Bridges.cadlagStoppedObservable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:20:05.694294+00:00
-- url     : https://prove2.me/theorems/9b90cf1c-10a0-50df-bcab-fa37d2b969f7
-- title:
--   Measurable actual stopped reserve before control
-- statement:
--   Use the adapted càdlàg modification and measurable path evaluation to obtain a stopped-filtration measurable version, agreeing with the actual unstopped reserve at every finite stopping time.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cadlagStoppedObservable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (x : ℝ) :
    ∃ U : Ω → ℝ, Measurable[hτ.measurableSpace] U ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω=(t:WithTop ℝ≥0) → U ω=x+M.X t ω := by sorry
