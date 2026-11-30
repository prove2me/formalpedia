-- Prove2me | Theorems.hex_6e.hex_18.Thm_FD1D_HierarchicalDynamics_existsUnique_stationaryLaw
-- name    : FD1D.HierarchicalDynamics.existsUnique_stationaryLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:17.859158+00:00
-- url     : https://prove2.me/theorems/6e1891a4-d87a-523c-bfa6-74d3b24ecacb
-- title:
--   Hierarchical Dynamics: exists Unique stationary Law
-- statement:
--   The concrete count chain has a unique stationary law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bounds.lean#L127-L136
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bounds.lean#L127-L136

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.existsUnique_stationaryLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    ∃! μ : FiniteLaw (InventoryState (DyadicNode L) m),
      (kernel a ha hm).IsStationary μ := by sorry
