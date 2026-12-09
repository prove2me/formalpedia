-- Prove2me | Theorems.hex_5c.hex_95.Thm_Noba2021_Bridges_clippedStepCashExpectation
-- name    : Noba2021.Bridges.clippedStepCashExpectation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:37:20.215973+00:00
-- url     : https://prove2.me/theorems/5c9521a7-9912-52bb-a5cc-0aec3b991768
-- title:
--   Expected regulator cash for a single independent grid increment
-- statement:
--   Bound the expected cash by potential change, increment mean and mixed moment.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_1e.hex_c8.Thm_Noba2021_Bridges_clippedQuadraticCashIdentity
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.clippedStepCashExpectation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0 < a) (U Z : Ω → ℝ)
    (hU : Measurable U) (hband : ∀ ω, U ω ∈ Icc 0 a)
    (hZ : Integrable Z P) (hind : IndepFun (fun ω => a-2*U ω) Z P) :
    let V := fun ω => min a (max 0 (U ω+Z ω))
    let l := fun ω => max 0 (U ω+Z ω-a)
    let r := fun ω => max 0 (-(U ω+Z ω))
    let f := fun u : ℝ => u*(a-u)
    let k := fun z : ℝ => min (z^2) (2*a*|z|)
    a * (∫ ω, l ω+r ω ∂P) ≤
      (∫ ω, f (V ω) ∂P)-(∫ ω, f (U ω) ∂P)+a*|∫ ω, Z ω ∂P| + ∫ ω, k (Z ω) ∂P := by sorry
