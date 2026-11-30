-- Prove2me | Theorems.hex_a4.hex_71.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwapWithGap
-- name    : FD1D.TreeSymmetry.stateAggregate_count_subtreeSwapWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:18:59.131801+00:00
-- url     : https://prove2.me/theorems/a471565a-6267-56be-a6c1-cc655dc63366
-- title:
--   Tree Symmetry: state Aggregate count subtree Swap With Gap
-- statement:
--   The Tree Symmetry construction uses the state Aggregate count subtree Swap With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L834-L843
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L834-L843

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.stateAggregate_count_subtreeSwapWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m)
    {s : ℕ} (hsr : s ≤ r) (w : DyadicNode ((d + 1) + s)) :
    (stateAggregate (inventorySwapWithGap v r hlevel x)).count
        ((d + 1) + s) (subtreeSwap v s w) =
      (stateAggregate x).count ((d + 1) + s) w := by sorry
