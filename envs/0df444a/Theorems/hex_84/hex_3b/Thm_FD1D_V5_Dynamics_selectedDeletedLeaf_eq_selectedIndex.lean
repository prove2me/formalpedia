-- Prove2me | Theorems.hex_84.hex_3b.Thm_FD1D_V5_Dynamics_selectedDeletedLeaf_eq_selectedIndex
-- name    : FD1D.V5.Dynamics.selectedDeletedLeaf_eq_selectedIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:53:08.191157+00:00
-- url     : https://prove2.me/theorems/843bd4de-adeb-5ae3-8427-68cc10bd5d57
-- title:
--   Dynamics: selected Deleted Leaf eq selected Index
-- statement:
--   Away from the null boundary `u = 0`, the old leaf of the selected concrete
--   slot is exactly the leaf selected by the hierarchical mass tree.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L296-L310
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L296-L310

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.selectedDeletedLeaf_eq_selectedIndex
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (fallback : Fin m)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu0 : u ≠ 0) :
    selectedDeletedLeaf a C fallback u =
      (stateDyadicMass a C.countState).selectedIndex u := by sorry
