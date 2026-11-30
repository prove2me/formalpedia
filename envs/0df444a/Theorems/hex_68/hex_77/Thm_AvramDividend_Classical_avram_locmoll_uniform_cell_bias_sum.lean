-- Prove2me | Theorems.hex_68.hex_77.Thm_AvramDividend_Classical_avram_locmoll_uniform_cell_bias_sum
-- name    : AvramDividend.Classical.avram_locmoll_uniform_cell_bias_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:19.76821+00:00
-- url     : https://prove2.me/theorems/687765ef-2f8d-4d2c-a23e-8c365e93eb05
-- title:
--   Uniform per-cell expectation error gives a vanishing total on uniform grids
-- statement:
--   Uniform per-cell expectation error gives a vanishing total on uniform grids
-- source:
--   Uniform small-time generator convergence and predictable masked bias 1eb9bc98-adbe-47be-abb8-d36439de3a51

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_uniform_cell_bias_sum
    (T : ℝ) (hT : 0 ≤ T) (A B : ℕ → ℕ → ℝ)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ i ∈ Finset.range (n+1), |A n i-B n i| ≤ T/((n : ℝ)+1)*ε) :
    Tendsto (fun n => (∑ i ∈ Finset.range (n+1), A n i) -
      ∑ i ∈ Finset.range (n+1), B n i) atTop (𝓝 0) := by sorry
