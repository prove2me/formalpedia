-- Prove2me | Theorems.hex_d5.hex_89.Thm_FD1D_TreeSymmetry_stateAggregate_count_leafSwap
-- name    : FD1D.TreeSymmetry.stateAggregate_count_leafSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:30.42374+00:00
-- url     : https://prove2.me/theorems/d58904e4-7313-5030-8ac7-7f3b73a55ab5
-- title:
--   Tree Symmetry: state Aggregate count leaf Swap
-- statement:
--   The Tree Symmetry construction uses the state Aggregate count leaf Swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L911-L917
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L911-L917

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.stateAggregate_count_leafSwap
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateAggregate (inventorySwap hdL v x)).count L
        (leafSwap hdL v w) =
      (stateAggregate x).count L w := by sorry
