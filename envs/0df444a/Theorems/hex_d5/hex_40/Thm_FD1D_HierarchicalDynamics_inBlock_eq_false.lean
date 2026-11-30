-- Prove2me | Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
-- name    : FD1D.HierarchicalDynamics.inBlock_eq_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:14:21.523932+00:00
-- url     : https://prove2.me/theorems/d540d848-57b9-4aec-b43e-e632f78ee39c
-- title:
--   Hierarchical Dynamics: in Block eq false
-- statement:
--   The Hierarchical Dynamics construction uses the in Block eq false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L375-L378
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L375-L378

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

theorem FD1D.HierarchicalDynamics.inBlock_eq_false
    {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} :
    inBlock S i = false ↔ i ∉ S := by sorry
