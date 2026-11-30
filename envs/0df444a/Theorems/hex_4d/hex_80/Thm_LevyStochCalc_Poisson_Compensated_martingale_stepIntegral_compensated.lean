-- Prove2me | Theorems.hex_4d.hex_80.Thm_LevyStochCalc_Poisson_Compensated_martingale_stepIntegral_compensated
-- name    : LevyStochCalc.Poisson.Compensated.martingale_stepIntegral_compensated
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T22:48:34.55716+00:00
-- url     : https://prove2.me/theorems/4d80a6b9-2d44-4ad1-8119-e37463077d6c
-- title:
--   martingale stepIntegral compensated
-- statement:
--   The source theorem `LevyStochCalc.Poisson.Compensated.martingale_stepIntegral_compensated` is extracted from `LevyStochCalc.Poisson.CompensatedDensityStepIntegral`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_09.hex_e3.Def_LevyStochCalc_Poisson_CompensatedDensityStepIntegral_F000
import Definitions.hex_79.hex_75.Def_LevyStochCalc_Poisson_Filtered_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Step (finite-sum) predictable integrands

The compensated integral of a finite family of simple predictable integrands, its martingale
property and square-integrability on the natural filtration, together with the covariance
identities for compensated masses of disjoint and of nested space-time sets that underlie the
`L²` isometry.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

/-! ### Step (finite-sum) predictable integrands

The mark-discretised approximant is rank-`>1` in the mark, so it is a finite
`ℝ`-combination of `SimplePredictable` pieces rather than a single one. Its
compensated integral is the sum of the pieces' integrals, and (being a sum of the
per-piece martingales) it is again a martingale on the natural filtration. -/

theorem _root_.LevyStochCalc.Poisson.Compensated.martingale_stepIntegral_compensated
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    {T : ℝ} {k : ℕ} (Φ : Fin k → SimplePredictable Ω E ν T)
    (h_adapt : ∀ j : Fin k, ∀ i : Fin (Φ j).N,
      @MeasureTheory.StronglyMeasurable Ω ℝ _
        (ℱ ((Φ j).partition i.castSucc))
        ((Φ j).ξ i)) :
    MeasureTheory.Martingale (fun t : ℝ => stepIntegral N Φ t)
      ℱ P := by sorry
