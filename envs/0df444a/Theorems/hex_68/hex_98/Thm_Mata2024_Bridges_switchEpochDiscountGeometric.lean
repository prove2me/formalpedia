-- Prove2me | Theorems.hex_68.hex_98.Thm_Mata2024_Bridges_switchEpochDiscountGeometric
-- name    : Mata2024.Bridges.switchEpochDiscountGeometric
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:46.302523+00:00
-- url     : https://prove2.me/theorems/68982a9e-eae2-552b-9a8d-80190edc498c
-- title:
--   Geometric bound for expected discount at switch epochs
-- statement:
--   The conditional expected holding-time discount is strictly less than one for each of finitely many regimes, giving a uniform geometric bound.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchEpochDiscountGeometric {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (a : ℝ) (ha : 0 < a) :
    ∃ ρ : ℝ≥0∞, ρ < 1 ∧ ∀ n : ℕ,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ))) ∂S.Pmap i) ≤ ρ^n := by sorry
