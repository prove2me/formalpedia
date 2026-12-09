-- Prove2me | Theorems.hex_49.hex_d6.Thm_Noba2021_Bridges_lowerInjectionCellSlopeFromDensity
-- name    : Noba2021.Bridges.lowerInjectionCellSlopeFromDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:13.68434+00:00
-- url     : https://prove2.me/theorems/49d6fe22-abbd-53cb-89ac-736e322bb26d
-- title:
--   Continuous lower injection chord converges to the boundary capital slope
-- statement:
--   When the primitive density has the correct boundary limit, each shrinking lower-control chord inherits that slope from its interval integral.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.lowerInjectionCellSlopeFromDensity (w d : ℝ → ℝ) (β : ℝ)
    (hI : ∀ x y, IntervalIntegrable d volume x y)
    (hP : ∀ x y, x≤y → w y-w x=∫ z in x..y, d z)
    (hd : Tendsto d (𝓝 (0:ℝ)) (𝓝 β))
    (y r : ℕ → ℝ) (hY : Tendsto y atTop (𝓝 0)) (hR : Tendsto r atTop (𝓝 0))
    (hR₀ : ∀ᶠ n in atTop, 0<r n) :
    Tendsto (fun n => (w (y n)-w (y n-r n))/r n) atTop (𝓝 β) := by sorry
