-- Prove2me | Theorems.hex_70.hex_46.Thm_StrictBreakpointFeasibility_feasible_iff_isolated_breakpoint
-- name    : StrictBreakpointFeasibility.feasible_iff_isolated_breakpoint
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T10:57:23.811918+00:00
-- url     : https://prove2.me/theorems/704681a8-3ba5-5a9f-861b-168bc6fcd08c
-- title:
--   A strict-threshold feasible set can consist of a single breakpoint
-- statement:
--   Consider the two affine rates $t$ and $1-t$, and count how many are strictly greater than $1/2$. If the count must be zero, the feasible set is exactly $\{1/2\}$. Thus a strict-threshold feasible point can lie at an isolated breakpoint and be missed by checking only the open intervals between breakpoints.
-- source:
--   TradeCatLabs research event S03:v2:20261129T205245Z:01, Git revision 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Definitions.hex_b5.hex_b3.Def_T69StrictBreakpoint

theorem StrictBreakpointFeasibility.feasible_iff_isolated_breakpoint (t : ℝ) : StrictBreakpointFeasibility.feasible t (1 / 2) 0 ↔ t = 1 / 2 := by sorry
