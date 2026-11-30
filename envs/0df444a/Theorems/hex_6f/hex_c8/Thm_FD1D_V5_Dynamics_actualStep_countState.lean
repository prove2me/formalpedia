-- Prove2me | Theorems.hex_6f.hex_c8.Thm_FD1D_V5_Dynamics_actualStep_countState
-- name    : FD1D.V5.Dynamics.actualStep_countState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:40.904428+00:00
-- url     : https://prove2.me/theorems/6fc84e69-d40e-43fb-bb70-69f0cecbbb83
-- title:
--   Dynamics: actual Step count State
-- statement:
--   The spatial update projects exactly to deletion of the selected slot's old
--   leaf followed by insertion of the uniform-arrival leaf.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L278-L290
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L278-L290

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

theorem FD1D.V5.Dynamics.actualStep_countState
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m)
    (u v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    (actualStep a C fallback u v hv).countState =
      InventoryState.move C.countState
        (selectedDeletedLeaf a C fallback u)
        (DyadicMass.uniformArrivalLeaf L v) := by sorry
