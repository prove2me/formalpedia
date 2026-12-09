-- Prove2me | Theorems.hex_a5.hex_88.Thm_Noba2021_Bridges_expectedDiscountedCashDifference
-- name    : Noba2021.Bridges.expectedDiscountedCashDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:21:52.503414+00:00
-- url     : https://prove2.me/theorems/a5889f4c-05c6-5c0a-a401-f65b727f174d
-- title:
--   A normalized expected cash difference is the cash of the normalized regulator gap
-- statement:
--   Use Stieltjes additivity and positive scaling and pass to finite real expectations.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cf.hex_78.Thm_Noba2021_Bridges_discountedCashPathAdd
import Theorems.hex_35.hex_b5.Thm_Noba2021_Bridges_discountedCashPathScale
import Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.expectedDiscountedCashDifference {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t))
    (hB : ∀ᵐ ω ∂P, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t)
    (hD : ∀ᵐ ω ∂P, Monotone (fun t => A t ω-B t ω) ∧ 0 ≤ A 0 ω-B 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω-B s ω) (Ici t) t)
    (q ε : ℝ) (hq : 0 < q) (hε : 0 < ε)
    (hf : (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) < ⊤) :
    let V (C : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, discountedIntegral q (fun t => C t ω) ∂P
    ((V A).toReal-(V B).toReal)/ε = (V (fun t ω => (A t ω-B t ω)/ε)).toReal := by sorry
