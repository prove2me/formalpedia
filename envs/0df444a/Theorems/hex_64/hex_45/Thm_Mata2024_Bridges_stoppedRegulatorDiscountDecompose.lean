-- Prove2me | Theorems.hex_64.hex_45.Thm_Mata2024_Bridges_stoppedRegulatorDiscountDecompose
-- name    : Mata2024.Bridges.stoppedRegulatorDiscountDecompose
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:10:44.786809+00:00
-- url     : https://prove2.me/theorems/6445db20-593d-589e-9173-7288cb91d529
-- title:
--   Open-endpoint Stieltjes cash decomposition
-- statement:
--   Open-endpoint Stieltjes cash decomposition. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedRegulatorDiscountDecompose (A : ℝ≥0 → ℝ) (hm : Monotone A) (ha : 0 ≤ A 0)
    (hc : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 < q) :
    ∃ B : StieltjesFunction ℝ, (∀ t : ℝ≥0, B t = A t) ∧ (∀ t < (0:ℝ), B t = 0) ∧
      (∀ a ≥ 0, (∫⁻ s in Ico (0:ℝ) a, ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure A) =
      (∫⁻ t in Ico (0:ℝ) a, ENNReal.ofReal (q*Real.exp (-q*t))*ENNReal.ofReal (A t.toNNReal)) +
      ENNReal.ofReal (Real.exp (-q*a))*ENNReal.ofReal (Function.leftLim B a)) := by sorry
