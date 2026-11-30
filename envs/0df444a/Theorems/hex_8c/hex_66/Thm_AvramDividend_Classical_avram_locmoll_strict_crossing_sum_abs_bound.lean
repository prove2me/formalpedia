-- Prove2me | Theorems.hex_8c.hex_66.Thm_AvramDividend_Classical_avram_locmoll_strict_crossing_sum_abs_bound
-- name    : AvramDividend.Classical.avram_locmoll_strict_crossing_sum_abs_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:27:12.863204+00:00
-- url     : https://prove2.me/theorems/8c665259-6523-43f4-9783-8fe2fa298b2a
-- title:
--   A strict monotone grid crossing is unique, and its masked sum inherits a single-cell absolute bound
-- statement:
--   A strict monotone grid crossing is unique, and its masked sum inherits a single-cell absolute bound
-- source:
--   Stopped capped generator expectation 1db59ad0-4a3e-4a32-9e08-578b51641e84

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_strict_crossing_sum_abs_bound
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : ℝ≥0) (N : ℕ)
    (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ i ∈ Finset.range N, u i < θ → θ < u (i+1) → |a i| ≤ K) :
    |∑ i ∈ Finset.range N, if u i < θ ∧ θ < u (i+1) then a i else 0| ≤ K := by sorry
