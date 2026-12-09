-- Prove2me | Theorems.hex_a2.hex_c2.Thm_Noba2021_Bridges_verificationFromFiniteHorizons
-- name    : Noba2021.Bridges.verificationFromFiniteHorizons
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:15:45.67+00:00
-- url     : https://prove2.me/theorems/a2c2879b-0b67-5457-9f2b-286e1903c26f
-- title:
--   Perpetual verification from finite-horizon inequalities
-- statement:
--   Monotone dividend exhaustion, bounded injection cost and discounting turn finite-horizon policy bounds into a bound for the full optimization problem.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2e.hex_ce.Thm_Noba2021_Bridges_cashExhaustion
import Theorems.hex_54.hex_8c.Thm_Noba2021_Bridges_cashLimitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.verificationFromFiniteHorizons {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q β x B w₀ : ℝ)
    (hq : 0 < q) (hβ : 0 ≤ β)
    (hfin : ∀ (π : Policy Ω), Admissible M q x π → ∀ T : ℝ≥0,
      let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t))
        ∂(pathMeasure (fun s => π.L s ω)) ∂P
      let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t))
        ∂(pathMeasure (fun s => π.R s ω)) ∂P
      (L : EReal) - (β : EReal)*(R : EReal) + ((Real.exp (-q*(T : ℝ))*w₀ : ℝ) : EReal)
        ≤ (B : EReal)) : optimalValue M q β x ≤ (B : EReal) := by sorry
