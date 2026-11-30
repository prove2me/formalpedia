-- Prove2me | Theorems.hex_d8.hex_9a.Thm_FD1D_HierarchicalDynamics_deletionLabel_eq_zero_of_count_eq_zero
-- name    : FD1D.HierarchicalDynamics.deletionLabel_eq_zero_of_count_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:55:10.756692+00:00
-- url     : https://prove2.me/theorems/d89a5642-4edb-5715-9459-d38cd0bcbd85
-- title:
--   Hierarchical Dynamics: deletion Label eq zero of count eq zero
-- statement:
--   The Hierarchical Dynamics construction uses the deletion Label eq zero of count eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L793-L803
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L793-L803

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

theorem FD1D.HierarchicalDynamics.deletionLabel_eq_zero_of_count_eq_zero
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (v : DyadicNode d)
    (hzero : countLabel x d v = 0) :
    deletionLabel a x d v = 0 := by sorry
