-- Prove2me | Theorems.hex_98.hex_2a.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwap
-- name    : FD1D.TreeSymmetry.stateAggregate_count_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:35:58.709914+00:00
-- url     : https://prove2.me/theorems/982ae9b3-23f8-4a8f-b0db-48352beb00d6
-- title:
--   Tree Symmetry: state Aggregate count subtree Swap
-- statement:
--   Below the swapped children, canonical aggregate counts are carried to the
--   corresponding node by `subtreeSwap`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L300-L330
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L300-L330

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.stateAggregate_count_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    {r : ℕ} (hrn : r ≤ n) (w : DyadicNode ((d + 1) + r)) :
    (stateAggregate (inventoryPerm (subtreeSwap v n) x)).count
        ((d + 1) + r) (subtreeSwap v r w) =
      (stateAggregate x).count ((d + 1) + r) w := by sorry
