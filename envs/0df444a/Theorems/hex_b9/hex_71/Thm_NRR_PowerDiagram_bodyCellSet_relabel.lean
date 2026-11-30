-- Prove2me | Theorems.hex_b9.hex_71.Thm_NRR_PowerDiagram_bodyCellSet_relabel
-- name    : NRR.PowerDiagram.bodyCellSet_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:44.295334+00:00
-- url     : https://prove2.me/theorems/b9719da9-750e-5107-93cf-f706931b544b
-- title:
--   Power Diagram: body Cell Set relabel
-- statement:
--   **Restricted power cell relabeling.** The restricted cell (intersection with the body `K`)
--   relabels by `σ.symm`, inheriting the relabeling of the underlying power cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L36-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L36-L41

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellSet_relabel
    (K : Geometry.ConvexBody Plane) (σ : Equiv.Perm (Fin n))
    (t : Fin n → Plane) (u : Fin n → ℝ) (i : Fin n) :
    PowerDiagram.bodyCellSet K (fun j => t (σ.symm j)) (fun j => u (σ.symm j)) i
      = PowerDiagram.bodyCellSet K t u (σ.symm i) := by sorry
