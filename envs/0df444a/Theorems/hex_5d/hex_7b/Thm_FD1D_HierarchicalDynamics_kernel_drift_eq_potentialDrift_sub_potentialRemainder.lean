-- Prove2me | Theorems.hex_5d.hex_7b.Thm_FD1D_HierarchicalDynamics_kernel_drift_eq_potentialDrift_sub_potentialRemainder
-- name    : FD1D.HierarchicalDynamics.kernel_drift_eq_potentialDrift_sub_potentialRemainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:06.853897+00:00
-- url     : https://prove2.me/theorems/5d7b4823-830d-5e54-8eb1-2e157d4e22f1
-- title:
--   Hierarchical Dynamics: kernel drift eq potential Drift sub potential Remainder
-- statement:
--   Expanded form of the concrete one-step identity, exposing the generic
--   `potentialDrift` and `potentialRemainder` definitions directly.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L740-L748
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L740-L748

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

theorem FD1D.HierarchicalDynamics.kernel_drift_eq_potentialDrift_sub_potentialRemainder
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    ∑ y, kernel a ha hm x y *
        (statePotential a y - statePotential a x) =
      potentialDrift L a (countLabel x) (deletionLabel a x) -
        potentialRemainder L a (countLabel x) (deletionLabel a x) := by sorry
