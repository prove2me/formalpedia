-- Prove2me | Theorems.hex_c0.hex_ba.Thm_Noba2021_Bridges_measurableEverywhereCompactPathSup
-- name    : Noba2021.Bridges.measurableEverywhereCompactPathSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:48:54.546188+00:00
-- url     : https://prove2.me/theorems/c0baa881-2ae7-537f-89c3-4872de660b4d
-- title:
--   Compact running supremum is measurable
-- statement:
--   Use the countable dense path coordinates and the right endpoint.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.measurableEverywhereCompactPathSup {Ω : Type} [MeasurableSpace Ω]
    (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hm : ∀ t, Measurable (Y t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (hb : ∀ ω, BddAbove ((fun s => |Y s ω|) '' Icc 0 T)) :
    Measurable (fun ω => LevyExtrema.SBA.runSup (fun s => |Y s ω|) T) := by sorry
