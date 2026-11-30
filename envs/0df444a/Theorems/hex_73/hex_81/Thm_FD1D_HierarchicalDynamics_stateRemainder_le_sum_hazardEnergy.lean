-- Prove2me | Theorems.hex_73.hex_81.Thm_FD1D_HierarchicalDynamics_stateRemainder_le_sum_hazardEnergy
-- name    : FD1D.HierarchicalDynamics.stateRemainder_le_sum_hazardEnergy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:48:35.950819+00:00
-- url     : https://prove2.me/theorems/7381922f-6069-425f-a627-a44ede440322
-- title:
--   Hierarchical Dynamics: state Remainder le sum hazard Energy
-- statement:
--   The Hierarchical Dynamics construction uses the state Remainder le sum hazard Energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L880-L898
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L880-L898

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

theorem FD1D.HierarchicalDynamics.stateRemainder_le_sum_hazardEnergy
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateRemainder a x ≤
      ∑ d ∈ Finset.range L, stateHazardEnergy a x (d + 1) := by sorry
