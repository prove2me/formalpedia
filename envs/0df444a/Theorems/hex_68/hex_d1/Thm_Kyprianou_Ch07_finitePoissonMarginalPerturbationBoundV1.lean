-- Prove2me | Theorems.hex_68.hex_d1.Thm_Kyprianou_Ch07_finitePoissonMarginalPerturbationBoundV1
-- name    : Kyprianou.Ch07.finitePoissonMarginalPerturbationBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T14:25:32.95608+00:00
-- url     : https://prove2.me/theorems/68d1a4d8-9b63-5fca-a229-62aa9a6d122d
-- title:
--   Finite Poisson perturbation of bounded marginal tests
-- statement:
--   Convolve a probability measure with the compound Poisson distribution of a finite jump measure at time t. Its characteristic function acquires the usual compound Poisson multiplier. For every measurable test valued in [0,1], the change in expectation is bounded by t times the total jump intensity.

import Mathlib
import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
import Theorems.hex_4e.hex_65.Thm_Kyprianou_Ch03_momentCompoundPoissonCharFunV1
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.finitePoissonMarginalPerturbationBoundV1 (mu M : Measure ℝ) [IsProbabilityMeasure mu] [IsFiniteMeasure M]
    (t : NNReal) (f : ℝ → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    let C := KSATSingleFlip.Connect.compoundPoisson ((t : ENNReal) • M)
    IsProbabilityMeasure (mu ∗ C) ∧
    (∀ θ : ℝ, charFun (mu ∗ C) θ = charFun mu θ *
      Complex.exp (((t : ℝ) : ℂ) *
        ∫ x, (Complex.exp (Complex.I * (((θ*x : ℝ) : ℂ))) - 1) ∂M)) ∧
    |(∫ x, f x ∂(mu ∗ C)) - ∫ x, f x ∂mu| ≤
      (t : ℝ) * (M univ).toReal := by sorry
