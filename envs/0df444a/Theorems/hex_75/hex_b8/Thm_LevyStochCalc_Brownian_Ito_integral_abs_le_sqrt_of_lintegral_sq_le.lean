-- Prove2me | Theorems.hex_75.hex_b8.Thm_LevyStochCalc_Brownian_Ito_integral_abs_le_sqrt_of_lintegral_sq_le
-- name    : LevyStochCalc.Brownian.Ito.integral_abs_le_sqrt_of_lintegral_sq_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T19:43:25.748799+00:00
-- url     : https://prove2.me/theorems/75b84acb-bf77-4cf2-842a-ff0f52454b0c
-- title:
--   integral abs le sqrt of lintegral sq le
-- statement:
--   The source theorem `LevyStochCalc.Brownian.Ito.integral_abs_le_sqrt_of_lintegral_sq_le` is extracted from `LevyStochCalc.Brownian.ItoFormulaScalar`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_54.hex_5d.Def_LevyStochCalc_Brownian_ItoFormulaScalar_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Itô's formula for a scalar Itô process

For a continuous adapted version `X` of `X₀ + ∫ b ds + ∫ H dW` with bounded coefficients and
`f` twice differentiable with bounded derivatives and a Lipschitz second derivative,

  `f(X_T) − f(X_0) = ∫_0^T f'(X_s) b_s ds + ∫_0^T f'(X_s) H_s dW_s
      + ½ ∫_0^T f''(X_s) H_s² ds`

almost surely. The proof telescopes the second-order Taylor expansion over a uniform grid and
bounds the four resulting errors, all of which vanish as the mesh does.

## Main statements

* `LevyStochCalc.Brownian.Ito.itoGridError` — the `L¹` error of the grid approximation, as a
  function of the mesh.
* `LevyStochCalc.Brownian.Ito.IsItoVersion.integral_abs_itoFormula_le` — that error bounds the
  `L¹` defect of Itô's formula on every uniform grid.
* `LevyStochCalc.Brownian.Ito.IsItoVersion.itoFormula` — Itô's formula.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.LevyStochCalc.Brownian.Ito.integral_abs_le_sqrt_of_lintegral_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg : MeasureTheory.AEStronglyMeasurable g P) {V : ℝ} (hV0 : 0 ≤ V)
    (hle : ∫⁻ ω, (‖g ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ ENNReal.ofReal V) :
    MeasureTheory.Integrable g P ∧ ∫ ω, |g ω| ∂P ≤ Real.sqrt V := by sorry
