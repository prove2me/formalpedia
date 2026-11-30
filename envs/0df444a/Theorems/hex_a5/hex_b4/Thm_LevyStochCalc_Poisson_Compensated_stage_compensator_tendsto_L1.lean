-- Prove2me | Theorems.hex_a5.hex_b4.Thm_LevyStochCalc_Poisson_Compensated_stage_compensator_tendsto_L1
-- name    : LevyStochCalc.Poisson.Compensated.stage_compensator_tendsto_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T18:55:50.71488+00:00
-- url     : https://prove2.me/theorems/a5b4f6e8-44c3-4a5c-ad83-e801253f6ae3
-- title:
--   stage compensator tendsto L1
-- statement:
--   The source theorem `LevyStochCalc.Poisson.Compensated.stage_compensator_tendsto_L1` is extracted from `LevyStochCalc.Poisson.CompensatedProcessQuadVar`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_85.hex_d0.Def_LevyStochCalc_Poisson_CompensatedProcessQuadVar_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The quadratic-variation martingale of the compensated integral process

The compensated square `t ↦ F_t² − ∫_0^t ∫_E φ(u, e)² ν(de) du` of the `L²` integral process
`F` is a martingale on the filtration `ℱ` of the integral and on its right-continuation `ℱ₊`,
`ℱ₊ t = ⨅ s > t, ℱ s` (no null sets are added). The stage compensated squares are martingales
(`MarkStep.martingale_sq_sub_compensator`) and converge in `L¹` to the compensated square of the
process: the stage integrands converge to `φ` in `L²` of the product measure on
`Ω × [0, t] × E`, so their squares converge in `L¹`, and the `L¹(P)`-distance of the compensators
is dominated by the joint `L¹`-distance.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

section Compensator

variable (ν : Measure E) (φ : Ω → ℝ → E → ℝ)

end Compensator

variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  (N : PoissonRandomMeasure P ν) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration
    N ℱ)
  (φ : Ω → ℝ → E → ℝ)
  (h_meas : Measurable (fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2))
  (h_progMeas : Probability.MarkedProgressivelyMeasurable ℱ φ)
  (h_sq_int_global : ∀ T : ℝ, 0 < T →
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)

include hℱ in

theorem _root_.LevyStochCalc.Poisson.Compensated.stage_compensator_tendsto_L1 (t : ℝ) :
    Tendsto (fun n => eLpNorm (fun ω =>
      (master N ℱ φ h_meas h_progMeas h_sq_int_global n).2.compensator t ω
        - compensator ν φ t ω) 1 P) atTop (𝓝 0) := by sorry
