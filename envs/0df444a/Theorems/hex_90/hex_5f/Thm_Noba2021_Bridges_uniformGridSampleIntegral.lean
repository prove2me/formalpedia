-- Prove2me | Theorems.hex_90.hex_5f.Thm_Noba2021_Bridges_uniformGridSampleIntegral
-- name    : Noba2021.Bridges.uniformGridSampleIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:35:10.426478+00:00
-- url     : https://prove2.me/theorems/905fa8f9-1950-59fc-bb93-98ca6bee320a
-- title:
--   Exact integral of a sampled uniform-grid step function
-- statement:
--   Integrate one cell at a time; each right-closed cell has length equal to the fixed grid mesh.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.uniformGridSampleIntegral (T : ℝ) (hT : 0<T) (n : ℕ) (g : ℕ → ℝ) :
    let δ := T/((n:ℝ)+1)
    let k (s : ℝ) := ⌈s/δ⌉₊ - 1
    let G (s : ℝ) := g (k s)
    IntegrableOn G (Ioc 0 T) volume ∧
      (∫ s in Ioc (0:ℝ) T,G s)=δ*(∑ i ∈ Finset.range (n+1),g i) := by sorry
