-- Prove2me | Theorems.hex_49.hex_40.Thm_Noba2021_Bridges_finitePositivePoissonLevyProcess
-- name    : Noba2021.Bridges.finitePositivePoissonLevyProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:13.14955+00:00
-- url     : https://prove2.me/theorems/4940a963-a377-5a05-84ea-7c768fd85367
-- title:
--   Construct the genuine finite positive-jump Lévy process from a Poisson random measure
-- statement:
--   Use the finite-region Poisson stochastic integral, and obtain coordinate measurability by its nonnegative integral representation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Theorems.hex_38.hex_df.Thm_Kyprianou_finiteRegionPoissonIntegralCh02V3
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositivePoissonLevyProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν] (hfin : ν (Ioi 0)<⊤)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    let J (t : ℝ≥0) (ω : Ω) :=
      ∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ), z.2 ∂N.N ω
    IsLevyProcess J P ∧ (∀ t, Measurable (J t)) ∧
    ∀ t ξ, charFun (P.map (J t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂ν)) := by sorry
