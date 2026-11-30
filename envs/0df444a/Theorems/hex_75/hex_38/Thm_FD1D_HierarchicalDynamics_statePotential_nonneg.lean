-- Prove2me | Theorems.hex_75.hex_38.Thm_FD1D_HierarchicalDynamics_statePotential_nonneg
-- name    : FD1D.HierarchicalDynamics.statePotential_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:34:29.58657+00:00
-- url     : https://prove2.me/theorems/75389623-f020-43d6-b13c-f5ee9efde701
-- title:
--   Hierarchical Dynamics: state Potential nonneg
-- statement:
--   The Hierarchical Dynamics construction uses the state Potential nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L927-L931
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L927-L931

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

theorem FD1D.HierarchicalDynamics.statePotential_nonneg
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ statePotential a x := by sorry
