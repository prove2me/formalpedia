-- Prove2me | Theorems.hex_b0.hex_e0.Thm_Noba2021_Bridges_compensatedExponentCutoffSplit
-- name    : Noba2021.Bridges.compensatedExponentCutoffSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:48:19.274726+00:00
-- url     : https://prove2.me/theorems/b0e0eee3-4de0-50d0-bfa2-4135e382c46c
-- title:
--   Exact characteristic exponent split at an arbitrary cutoff
-- statement:
--   Separate the compensated small-jump measure from the uncompensated finite jump law and retain its exact drift correction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.compensatedExponentCutoffSplit (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (ξ η : ℝ)
    (hη : 0 < η) :
    let S := {z : ℝ | |z| < η}
    let A := {z : ℝ | η ≤ |z|}
    let c (z : ℝ) : ℂ := if |z| < 1 then (z:ℂ) else 0
    (∫ z, levyCompensatedIntegrand ξ z ∂μ) =
      (∫ z in S, levyCompensatedIntegrand ξ z ∂μ) +
        (∫ z in A, Complex.exp ((z:ℂ)*(ξ:ℂ)*Complex.I)-1 ∂μ) -
          (ξ:ℂ)*Complex.I*(∫ z in A, c z ∂μ) := by sorry
