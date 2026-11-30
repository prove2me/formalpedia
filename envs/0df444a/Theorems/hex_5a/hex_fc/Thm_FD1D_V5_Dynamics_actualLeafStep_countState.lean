-- Prove2me | Theorems.hex_5a.hex_fc.Thm_FD1D_V5_Dynamics_actualLeafStep_countState
-- name    : FD1D.V5.Dynamics.actualLeafStep_countState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:35:21.807056+00:00
-- url     : https://prove2.me/theorems/5afc3144-b4e1-5720-a286-35c805ebd486
-- title:
--   Dynamics: actual Leaf Step count State
-- statement:
--   The leaf-conditioned spatial update projects exactly to the finite count
--   move, including the zero-probability empty-deletion case.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L226-L261
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L226-L261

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

theorem FD1D.V5.Dynamics.actualLeafStep_countState
    (C : SupplyConfiguration L m) (fallback : Fin m)
    (deleted arrived : DyadicNode L) (v : ℝ)
    (hv : v ∈ dyadicCell arrived) :
    (actualLeafStep C fallback deleted arrived v hv).countState =
      InventoryState.move C.countState deleted arrived := by sorry
