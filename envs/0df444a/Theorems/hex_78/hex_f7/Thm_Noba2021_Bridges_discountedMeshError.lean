-- Prove2me | Theorems.hex_78.hex_f7.Thm_Noba2021_Bridges_discountedMeshError
-- name    : Noba2021.Bridges.discountedMeshError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:18:32.59177+00:00
-- url     : https://prove2.me/theorems/78f71ecc-d0eb-5b9d-9d51-f3f0e1c23135
-- title:
--   Discounted generator error vanishes over the finite grid
-- statement:
--   A uniform rate remainder and the second-order discount correction together vanish after summing the grid steps.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedMeshError (q C : ℝ) (hq : 0 ≤ q) (hC : 0 ≤ C) (T : ℝ≥0)
    (e : ℝ → ℝ) (he : ∀ t, 0 ≤ e t)
    (ht : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0)) :
    let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
    let E (n : ℕ) := δ n*e (δ n)+C*(Real.exp (q*δ n)-(1+q*δ n))
    (∀ n, 0 ≤ E n) ∧ Tendsto (fun n : ℕ => ((n:ℝ)+1)*E n) atTop (𝓝 0) := by sorry
