-- Prove2me | Theorems.hex_c0.hex_1d.Thm_NRR_PowerDiagram_mem_cell
-- name    : NRR.PowerDiagram.mem_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:21:16.379818+00:00
-- url     : https://prove2.me/theorems/c01dfd2b-efa9-5588-934c-35ac2ff0ead9
-- title:
--   Power Diagram: mem cell
-- statement:
--   Membership in a power cell: `x` lies in `cell s w i` iff `i` is (weakly) power‑closest to
--   `x` among all sites.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L22-L23
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L22-L23

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.mem_cell (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) (x : E2) :
    x ∈ cell s w i ↔ ∀ j, powerDist s w i x ≤ powerDist s w j x := by sorry
