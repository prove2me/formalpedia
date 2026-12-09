-- Prove2me | Theorems.hex_59.hex_e6.Thm_Noba2021_Bridges_expectedDiscountedDifference
-- name    : Noba2021.Bridges.expectedDiscountedDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:55:05.819617+00:00
-- url     : https://prove2.me/theorems/59e6c47b-a85b-5662-a53e-2629891ed6de
-- title:
--   Expected paired cash difference inherits bounds
-- statement:
--   Integrate the path measure sum and use finite discounted cash.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_36.hex_fc.Thm_Noba2021_Bridges_cashPathAdd
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.expectedDiscountedDifference {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℝ≥0 → Ω → ℝ) (q : ℝ) (l u : Ω → ℝ)
    (hl : Integrable l P) (hu : Integrable u P)
    (hln : 0 ≤ᵐ[P] l) (hun : 0 ≤ᵐ[P] u)
    (hBm : AEMeasurable (fun ω => discountedIntegral q (fun t => B t ω)) P)
    (h : ∀ᵐ ω ∂P, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      Monotone (fun t => A t ω-B t ω) ∧ 0 ≤ A 0 ω-B 0 ω)
    (hbd : ∀ᵐ ω ∂P, ENNReal.ofReal (l ω) ≤ discountedIntegral q (fun t => A t ω-B t ω) ∧
      discountedIntegral q (fun t => A t ω-B t ω) ≤ ENNReal.ofReal (u ω))
    (hA : (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) < ⊤)
    (hB : (∫⁻ ω, discountedIntegral q (fun t => B t ω) ∂P) < ⊤) :
    let a := (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P).toReal
    let b := (∫⁻ ω, discountedIntegral q (fun t => B t ω) ∂P).toReal
    (∫ ω, l ω ∂P) ≤ a-b ∧ a-b ≤ ∫ ω, u ω ∂P := by sorry
