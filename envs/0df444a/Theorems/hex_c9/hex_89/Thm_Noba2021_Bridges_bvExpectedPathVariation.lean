-- Prove2me | Theorems.hex_c9.hex_89.Thm_Noba2021_Bridges_bvExpectedPathVariation
-- name    : Noba2021.Bridges.bvExpectedPathVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:21:34.305201+00:00
-- url     : https://prove2.me/theorems/c989763f-6083-5c93-966e-a2ddf22f6057
-- title:
--   Finite expected total variation for the actual model
-- statement:
--   Stationary increments and the bounded-variation moment bound control the actual expected total variation linearly.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_b3.hex_43.Thm_Noba2021_Bridges_bvLinearIncrementMoment
import Theorems.hex_27.hex_e9.Thm_Noba2021_Bridges_expectedVariationDyadic
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bvExpectedPathVariation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (hBV : BV M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, eVariationOn (fun s => M.X s ω) (Icc 0 t) ∂P) ≤ (t:ℝ≥0∞)*C := by sorry
