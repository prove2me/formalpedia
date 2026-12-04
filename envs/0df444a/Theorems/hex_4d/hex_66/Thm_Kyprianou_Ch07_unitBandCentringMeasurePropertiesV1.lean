-- Prove2me | Theorems.hex_4d.hex_66.Thm_Kyprianou_Ch07_unitBandCentringMeasurePropertiesV1
-- name    : Kyprianou.Ch07.unitBandCentringMeasurePropertiesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T14:39:19.747791+00:00
-- url     : https://prove2.me/theorems/4d66164e-b690-5c92-9005-baa1880a32ea
-- title:
--   Centring a Lévy measure on the closed unit band
-- statement:
--   Restrict a Lévy measure to the closed unit band and add finite endpoint atoms to cancel the drift. The resulting measure retains all strict small jumps, has bounded support and integrable large jumps, and is centred.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.unitBandCentringMeasurePropertiesV1 (Pi : Measure ℝ) (b : ℝ) (hPi : ProbabilityTheory.IsLevyMeasure Pi) :
    ∃ (Kp Kn : NNReal),
      let nu := Pi.restrict (Icc (-1) 1) + (Kp:ENNReal) • Measure.dirac 1 +
        (Kn:ENNReal) • Measure.dirac (-1)
      ProbabilityTheory.IsLevyMeasure nu ∧
      nu.restrict {x : ℝ | |x| < 1} = Pi.restrict {x : ℝ | |x| < 1} ∧
      nu (Icc (-1) 1)ᶜ = 0 ∧
      IntegrableOn (fun x : ℝ => x) {x : ℝ | 1 ≤ |x|} nu ∧
      b + (∫ x in {x : ℝ | 1 ≤ |x|}, x ∂nu) = 0 := by sorry
