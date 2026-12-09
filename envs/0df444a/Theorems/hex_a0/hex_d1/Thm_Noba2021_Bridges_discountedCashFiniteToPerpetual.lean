-- Prove2me | Theorems.hex_a0.hex_d1.Thm_Noba2021_Bridges_discountedCashFiniteToPerpetual
-- name    : Noba2021.Bridges.discountedCashFiniteToPerpetual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:06.522242+00:00
-- url     : https://prove2.me/theorems/a0d1d7b7-419b-5e6e-a793-d2977d0dc86c
-- title:
--   Finite-horizon discounted cash converges to the perpetual cash flow
-- statement:
--   Use the increasing positive-time exhaustion twice and finite perpetual value to pass to real expectations.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCashFiniteToPerpetual {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (q : ℝ)
    (hSupport : ∀ᵐ ω ∂P, pathMeasure (fun t => A t ω) (Ici (0:ℝ))ᶜ=0)
    (hMeas : ∀ n : ℕ, AEMeasurable (fun ω =>
      ∫⁻ s in Icc (0:ℝ) (n:ℝ),ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure (fun t => A t ω)) P)
    (hFin : (∫⁻ ω,discountedIntegral q (fun t => A t ω) ∂P) < ⊤) :
    Tendsto (fun n : ℕ =>
      (∫⁻ ω,∫⁻ s in Icc (0:ℝ) (n:ℝ),ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure (fun t => A t ω) ∂P).toReal)
      atTop (𝓝 (∫⁻ ω,discountedIntegral q (fun t => A t ω) ∂P).toReal) := by sorry
