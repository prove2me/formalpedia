-- Prove2me | Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
-- name    : FD1D.HierarchicalPolicy.intervalMass_rightChild
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:30:19.114562+00:00
-- url     : https://prove2.me/theorems/a9dd7249-a43d-47b7-8dd1-16cefc1dee85
-- title:
--   Hierarchical Policy: interval Mass right Child
-- statement:
--   The Hierarchical Policy construction uses the interval Mass right Child property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L122-L124
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L122-L124

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.intervalMass_rightChild (d : ℕ) (v : DyadicNode d) :
    intervalMass (d + 1) (rightChild v) = intervalMass d v / 2 := by sorry
