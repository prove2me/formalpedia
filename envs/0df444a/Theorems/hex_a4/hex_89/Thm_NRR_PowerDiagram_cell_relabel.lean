-- Prove2me | Theorems.hex_a4.hex_89.Thm_NRR_PowerDiagram_cell_relabel
-- name    : NRR.PowerDiagram.cell_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:32.683445+00:00
-- url     : https://prove2.me/theorems/a4897f0d-6659-5890-91f2-bbcc6fe0b059
-- title:
--   Power Diagram: cell relabel
-- statement:
--   **Power cell relabeling.** Precomposing both the sites and the weights by `σ.symm`
--   reindexes the power cell: the `i`-th cell of the relabeled data is the `σ.symm i`-th cell of
--   the original data. This is because `powerDist (t∘σ.symm) (u∘σ.symm) i x = powerDist t u (σ.symm i) x`
--   and the universally-quantified `j` in the cell condition ranges bijectively via `σ.symm`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L24-L30
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L24-L30

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.PowerDiagram.cell_relabel
    (σ : Equiv.Perm (Fin n)) (t : Fin n → E2) (u : Fin n → ℝ) (i : Fin n) :
    PowerDiagram.cell (fun j => t (σ.symm j)) (fun j => u (σ.symm j)) i
      = PowerDiagram.cell t u (σ.symm i) := by sorry
