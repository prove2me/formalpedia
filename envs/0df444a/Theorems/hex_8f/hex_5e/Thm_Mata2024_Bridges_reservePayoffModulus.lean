-- Prove2me | Theorems.hex_8f.hex_5e.Thm_Mata2024_Bridges_reservePayoffModulus
-- name    : Mata2024.Bridges.reservePayoffModulus
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:35:37.866955+00:00
-- url     : https://prove2.me/theorems/8f5e7299-dcd0-5139-b8c2-72f5dcd0185b
-- title:
--   A regulated modulus for the discounted expected reserve payoff
-- statement:
--   Small stationary Lévy increments provide the vanishing modulus, and the expected regulators supply a monotone majorant. Discounting preserves this property.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.reservePayoffModulus {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (π : Policy Ω) (hπ : Admissible M q x π) (T : ℝ≥0)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0))
    (hW : ∀ u ≥ 0, ∀ v ≥ 0, |w u-w v| ≤ K*|u-v|) :
    let E (t : ℝ) := Real.exp (-q*t)*(∫ ω, w (reserve M x π t.toNNReal ω) ∂P)
    ∃ C : ℝ → ℝ, MonotoneOn C (Icc 0 (T:ℝ)) ∧
      ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 (T:ℝ), ∀ t ∈ Icc 0 (T:ℝ),
        s ≤ t → t-s ≤ d → |E t-E s| ≤ η+(C t-C s) := by sorry
