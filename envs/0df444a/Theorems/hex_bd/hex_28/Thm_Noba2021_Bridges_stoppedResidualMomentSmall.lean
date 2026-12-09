-- Prove2me | Theorems.hex_bd.hex_28.Thm_Noba2021_Bridges_stoppedResidualMomentSmall
-- name    : Noba2021.Bridges.stoppedResidualMomentSmall
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:37:47.486861+00:00
-- url     : https://prove2.me/theorems/bd289e54-f355-557b-addf-f93ecfe28eaa
-- title:
--   Order smaller than time for the remaining increment after a band exit
-- statement:
--   The strong Markov residual is bounded by the early exit probability times the uniform small-time absolute first moment of the original Lévy process.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_ff.Thm_Noba2021_Bridges_stoppedRemainingIncrementLaw
import Theorems.hex_63.hex_dc.Thm_Noba2021_Bridges_stoppedExitSmallTimeProbability
import Theorems.hex_4a.hex_09.Thm_Noba2021_Bridges_levySmallTimeTailAndAbsolute
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedResidualMomentSmall {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (r : ℝ) (hr : 0 < r)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|) :
    ∃ B C : ℝ≥0∞, B < ⊤ ∧ C < ⊤ ∧
      ∀ t : ℝ≥0, 0<t → t≤1 →
        (∫⁻ ω in {ω | τ ω < (t:WithTop ℝ≥0)},
          ENNReal.ofReal |M.X t ω-M.X ((τ ω).untopD 0) ω| ∂P) ≤
          (t:ℝ≥0∞)*B*ENNReal.ofReal
            (Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C.toReal*(t:ℝ)) := by sorry
