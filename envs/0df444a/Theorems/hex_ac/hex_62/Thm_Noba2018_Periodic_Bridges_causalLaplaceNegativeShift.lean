-- Prove2me | Theorems.hex_ac.hex_62.Thm_Noba2018_Periodic_Bridges_causalLaplaceNegativeShift
-- name    : Noba2018.Periodic.Bridges.causalLaplaceNegativeShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:35.749061+00:00
-- url     : https://prove2.me/theorems/ac62b727-229c-5667-9b0e-284c68bb9a70
-- title:
--   Unilateral Laplace transform of a negative translate of a causal function
-- statement:
--   Bound the shifted integrand by the original and use the exact full-line translation after zero extension.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_2f.hex_69.Thm_AvramDividend_Classical_weightedLaplace_integral_shift_real
import Theorems.hex_c1.hex_40.Thm_AvramDividend_Classical_weightedLaplace_integral_Ioi_of_zero_negative
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter AvramDividend.Classical
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalLaplaceNegativeShift (U : ℝ → ℝ) (hU0 : ∀ x < 0, U x = 0)
    (hUnn : ∀ x, 0 ≤ U x) (hUm : Monotone U)
    (θ : ℝ) (hInt : IntegrableOn (fun x => Real.exp (-(θ*x))*U x) (Ioi 0))
    (y : ℝ) (hy : y ≤ 0) :
    IntegrableOn (fun x => Real.exp (-(θ*x))*U (x+y)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U (x+y)) =
      Real.exp (θ*y)*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U x) := by sorry
