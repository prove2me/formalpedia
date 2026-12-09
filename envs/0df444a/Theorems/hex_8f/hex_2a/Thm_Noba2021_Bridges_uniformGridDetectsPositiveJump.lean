-- Prove2me | Theorems.hex_8f.hex_2a.Thm_Noba2021_Bridges_uniformGridDetectsPositiveJump
-- name    : Noba2021.Bridges.uniformGridDetectsPositiveJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:32:52.42788+00:00
-- url     : https://prove2.me/theorems/8f2a002f-bdec-5ea5-b72d-bbb4d8f77b1d
-- title:
--   Uniform-grid increments exactly detect a positive jump on a compact interval
-- statement:
--   Large upward mesh increments occur infinitely often iff the right-continuous path has a positive jump.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_4a.hex_51.Thm_Noba2021_Bridges_noUpwardJumpUniformLocalRise
import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformGridDetectsPositiveJump (f L : ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hl : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (L x))) (h0 : f 0≤L 0) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    (∃ s ∈ Ioc (0:ℝ) T, L s<f s) ↔
      ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
        1/((m:ℝ)+1)< f (((i:ℝ)+1)*δ n)-f ((i:ℝ)*δ n) := by sorry
