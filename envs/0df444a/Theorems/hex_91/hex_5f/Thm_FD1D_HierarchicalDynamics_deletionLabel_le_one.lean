-- Prove2me | Theorems.hex_91.hex_5f.Thm_FD1D_HierarchicalDynamics_deletionLabel_le_one
-- name    : FD1D.HierarchicalDynamics.deletionLabel_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:14:46.614293+00:00
-- url     : https://prove2.me/theorems/915ffee3-e9aa-40cc-bbc3-6bd0991145e8
-- title:
--   Hierarchical Dynamics: deletion Label le one
-- statement:
--   The Hierarchical Dynamics construction uses the deletion Label le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L780-L791
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L780-L791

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

theorem FD1D.HierarchicalDynamics.deletionLabel_le_one
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    deletionLabel a x d v ≤ 1 := by sorry
