-- Prove2me | Theorems.hex_9d.hex_40.Thm_NRR_PowerDiagram_powerDist_le_iff_halfspace
-- name    : NRR.PowerDiagram.powerDist_le_iff_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:15:19.207735+00:00
-- url     : https://prove2.me/theorems/9d4087cf-4618-5fe5-9457-72e63a1a365f
-- title:
--   Power Diagram: power Dist le iff halfspace
-- statement:
--   The pairwise power‑distance inequality is exactly membership in the closed half‑space with
--   normal `sepNormal s i j` and offset `sepOffset s w i j`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAlgebra.lean#L44-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAlgebra.lean#L44-L52

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.powerDist_le_iff_halfspace (s : Fin n → E2) (w : Fin n → ℝ)
    (i j : Fin n) (x : E2) :
    powerDist s w i x ≤ powerDist s w j x ↔
      x ∈ NRR.Halfspace.of (sepNormal s i j) (sepOffset s w i j) := by sorry
