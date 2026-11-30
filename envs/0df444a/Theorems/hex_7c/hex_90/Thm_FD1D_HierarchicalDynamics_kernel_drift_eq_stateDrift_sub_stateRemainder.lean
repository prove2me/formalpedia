-- Prove2me | Theorems.hex_7c.hex_90.Thm_FD1D_HierarchicalDynamics_kernel_drift_eq_stateDrift_sub_stateRemainder
-- name    : FD1D.HierarchicalDynamics.kernel_drift_eq_stateDrift_sub_stateRemainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:14:18.338965+00:00
-- url     : https://prove2.me/theorems/7c9013fc-dc72-44be-bb3e-1c7daec1a780
-- title:
--   Hierarchical Dynamics: kernel drift eq state Drift sub state Remainder
-- statement:
--   The conditional drift of the actual count-chain kernel is exactly the
--   policy's `D - R`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L720-L734
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L720-L734

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.kernel_drift_eq_stateDrift_sub_stateRemainder
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    ∑ y, kernel a ha hm x y *
        (statePotential a y - statePotential a x) =
      stateDrift a x - stateRemainder a x := by sorry
