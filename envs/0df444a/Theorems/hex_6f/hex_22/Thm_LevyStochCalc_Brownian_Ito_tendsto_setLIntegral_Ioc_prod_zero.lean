-- Prove2me | Theorems.hex_6f.hex_22.Thm_LevyStochCalc_Brownian_Ito_tendsto_setLIntegral_Ioc_prod_zero
-- name    : LevyStochCalc.Brownian.Ito.tendsto_setLIntegral_Ioc_prod_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T17:36:16.412338+00:00
-- url     : https://prove2.me/theorems/6f2238c1-d82c-45d5-b8ab-7b33a968f3bc
-- title:
--   tendsto setLIntegral Ioc prod zero
-- statement:
--   The source theorem `LevyStochCalc.Brownian.Ito.tendsto_setLIntegral_Ioc_prod_zero` is extracted from `LevyStochCalc.Brownian.ItoL2CompletionConvergence`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_15.hex_09.Def_LevyStochCalc_Brownian_ItoL2CompletionIncrement_F000
import Definitions.hex_11.hex_3e.Def_LevyStochCalc_Brownian_ItoL2CompletionIncrement_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian Itô integral: `L¹`/`L²` convergence and adapted approximation

Transfer of the martingale property along `L¹`-limits, criteria for `L¹`
convergence of squares from `L²` bounds, the endpoint `L²` bound for differences of
simple integrals, and the existence of an adapted `SimplePredictable` integrand
within a prescribed `L²([0, T] × Ω)` tolerance of a progressively measurable
square-integrable integrand, together with the norm and increment identities they
use.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.LevyStochCalc.Brownian.Ito.tendsto_setLIntegral_Ioc_prod_zero
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (φ : Ω → ℝ → ℝ≥0∞) (hφ : Measurable (Function.uncurry φ))
    {s₀ T : ℝ} (hs₀ : 0 ≤ s₀) (hs₀T : s₀ < T)
    (h_fin : ∫⁻ ω, ∫⁻ u in Set.Icc (0 : ℝ) T, φ ω u ∂volume ∂P ≠ ⊤) :
    Filter.Tendsto (fun r => ∫⁻ ω, ∫⁻ u in Set.Ioc s₀ r, φ ω u ∂volume ∂P)
      (nhdsWithin s₀ (Set.Ioi s₀)) (nhds 0) := by sorry
