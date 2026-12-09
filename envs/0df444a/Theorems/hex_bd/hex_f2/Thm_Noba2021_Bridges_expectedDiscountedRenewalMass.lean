-- Prove2me | Theorems.hex_bd.hex_f2.Thm_Noba2021_Bridges_expectedDiscountedRenewalMass
-- name    : Noba2021.Bridges.expectedDiscountedRenewalMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:16:44.666886+00:00
-- url     : https://prove2.me/theorems/bdf2eeba-4e4f-5b35-a9bd-24899b45c661
-- title:
--   Summable discounted arrival expectations give finite total pathwise renewal mass
-- statement:
--   Pass the nonnegative sum through expectation and use the exact finite series value.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.expectedDiscountedRenewalMass {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ℝ) (hq : 0 < q)
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ n, Measurable (T n))
    (hS : Summable (fun n => ∫ ω, disc q (T n ω) ∂P)) :
    (∫⁻ ω, ∑' n, ENNReal.ofReal (disc q (T n ω)) ∂P) =
      ENNReal.ofReal (∑' n, ∫ ω, disc q (T n ω) ∂P) ∧
      ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (disc q (T n ω))) < ⊤ := by sorry
