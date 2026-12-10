-- Prove2me | Theorems.hex_c0.hex_5b.Thm_Mata2024_Bridges_productMiddleSwap
-- name    : Mata2024.Bridges.productMiddleSwap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:30:10.119072+00:00
-- url     : https://prove2.me/theorems/c05b6a12-2ae0-5a47-9a51-ef9b4a43994a
-- title:
--   Product Middle Swap
-- statement:
--   Product Middle Swap. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.productMiddleSwap {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    ((a.prod b).prod (c.prod d)).map (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))) =
      (a.prod c).prod (b.prod d) := by sorry
