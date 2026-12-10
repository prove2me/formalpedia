-- Prove2me | Theorems.hex_5c.hex_a5.Thm_Mata2024_Bridges_cadlagTimeShiftCapped
-- name    : Mata2024.Bridges.cadlagTimeShiftCapped
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:26:10.493146+00:00
-- url     : https://prove2.me/theorems/5ca50fb0-da4f-5690-be48-f7a2309b5723
-- title:
--   Right-continuous paths with left limits under capped shifts
-- statement:
--   Right-continuous paths with left limits under capped shifts. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.cadlagTimeShiftCapped (Y : ℝ≥0 → ℝ) (hY : IsCadlag Y) (a T : ℝ≥0) :
    IsCadlag (fun t => Y (min T (a+t))) := by sorry
