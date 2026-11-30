-- Prove2me | Theorems.hex_92.hex_04.Thm_LevyStochCalc_Poisson_Compensated_martingale_simpleIntegral_sq_sub_compensator
-- name    : LevyStochCalc.Poisson.Compensated.martingale_simpleIntegral_sq_sub_compensator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T17:09:54.068194+00:00
-- url     : https://prove2.me/theorems/9204df1d-ca5c-4517-9993-b85d5b583760
-- title:
--   martingale simpleIntegral sq sub compensator
-- statement:
--   The source theorem `LevyStochCalc.Poisson.Compensated.martingale_simpleIntegral_sq_sub_compensator` is extracted from `LevyStochCalc.Poisson.CompensatedMartingaleQuadratic`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_3d.hex_85.Def_LevyStochCalc_Poisson_CompensatedMartingaleQuadratic_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Quadratic-variation martingale of the compensated simple integral

The set-level weighted isometry `∫ g·(Iₜ − Iₛ)² = ∑_i ν̂(Rᵢ).toReal · ∫ g·ξᵢ²` over the
increment boxes `Rᵢ = timeRect i t \ timeRect i s`, membership of `simpleIntegral N φ t` in
`L²(P)` at every running time, its vanishing at nonpositive times, and the resulting
martingale property of the compensated square
`t ↦ (simpleIntegral N φ t)² − ∫₀ᵗ ∫_E |φ(s,e)|² ν(de) ds` with respect to a Poisson
filtration; also the joint measurability of the simple integrand `eval` in `(s, e, ω)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

theorem _root_.LevyStochCalc.Poisson.Compensated.martingale_simpleIntegral_sq_sub_compensator
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    {T : ℝ} (φ : SimplePredictable Ω E ν T)
    (h_adapt : ∀ i : Fin φ.N, @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (φ.partition i.castSucc)) (φ.ξ i)) :
    MeasureTheory.Martingale
      (fun t ω => (simpleIntegral N φ t ω) ^ 2
        - ∫ s in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume)
      ℱ P := by sorry
