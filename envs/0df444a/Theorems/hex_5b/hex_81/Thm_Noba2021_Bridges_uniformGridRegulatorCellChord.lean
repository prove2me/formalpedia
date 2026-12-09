-- Prove2me | Theorems.hex_5b.hex_81.Thm_Noba2021_Bridges_uniformGridRegulatorCellChord
-- name    : Noba2021.Bridges.uniformGridRegulatorCellChord
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:35.37633+00:00
-- url     : https://prove2.me/theorems/5b810cff-4279-55eb-ae73-439ec688c378
-- title:
--   A shrinking regulator cell detects the regulator jump
-- statement:
--   The left and right grid endpoints approach the marked time from the corresponding sides.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformGridRegulatorCellChord (A : ℝ → ℝ) (T s l : ℝ) (hT : 0<T) (hs : s∈Ioc (0:ℝ) T)
    (hR : ContinuousWithinAt A (Ici s) s) (hL : Tendsto A (𝓝[<] s) (𝓝 l)) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
    Tendsto (fun n => A (((k n:ℝ)+1)*δ n)-A ((k n:ℝ)*δ n)) atTop (𝓝 (A s-l)) := by sorry
