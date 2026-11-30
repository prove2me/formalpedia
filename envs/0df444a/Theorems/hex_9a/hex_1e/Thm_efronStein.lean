-- Prove2me | Theorems.hex_9a.hex_1e.Thm_efronStein
-- name    : efronStein
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:59:25.021136+00:00
-- url     : https://prove2.me/theorems/9a1e1c33-fc4a-56b8-ac1f-36b92ad2708e
-- title:
--   efron Stein: efron Stein
-- statement:
--   **Efron-Stein Inequality**
--
--   For independent random variables and a square-integrable function f:
--     Var(f) ≤ ∑ᵢ E[(f - E^{(i)}f)²]
--
--   where E^{(i)}f is the conditional expectation given all variables except Xᵢ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1223-L2065
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean#L1223-L2065

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem efronStein (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ) :
    variance f μˢ ≤ ∑ i : Fin n, ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by sorry
