-- Prove2me | Theorems.hex_61.hex_a5.Thm_FD1D_completeHaarNode_intervalsSeparated_of_depth_eq
-- name    : FD1D.completeHaarNode_intervalsSeparated_of_depth_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:52.421957+00:00
-- url     : https://prove2.me/theorems/61a58790-e8ea-4edf-a549-54e639313baa
-- title:
--   FD1 D: complete Haar Node intervals Separated of depth eq
-- statement:
--   Distinct complete-tree nodes at the same depth have disjoint tent
--   interiors.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L22-L45
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L22-L45

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.completeHaarNode_intervalsSeparated_of_depth_eq
    {L : ℕ} (i j : CompleteHaarNode L) (hdepth : i.1 = j.1)
    (hij : i ≠ j) :
    IntervalsSeparated haarNodeLeft haarNodeWidth i j := by sorry
