-- Prove2me | Theorems.hex_5f.hex_3f.Thm_FD1D_HierarchicalDynamics_stateRemainder_bounds
-- name    : FD1D.HierarchicalDynamics.stateRemainder_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:35:05.90709+00:00
-- url     : https://prove2.me/theorems/5f3f312b-614a-4c0b-a105-8134d4a68651
-- title:
--   Hierarchical Dynamics: state Remainder bounds
-- statement:
--   The Hierarchical Dynamics construction uses the state Remainder bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L915-L925
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L915-L925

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

theorem FD1D.HierarchicalDynamics.stateRemainder_bounds
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ stateRemainder a x ∧
      stateRemainder a x ≤
        ∑ d ∈ Finset.range L, stateHazardEnergy a x (d + 1) ∧
      (∑ d ∈ Finset.range L, stateHazardEnergy a x (d + 1)) ≤
        (L : ℝ) * stateHazardEnergy a x L := by sorry
