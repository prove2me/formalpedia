-- Prove2me | Theorems.hex_c4.hex_2d.Thm_FD1D_HierarchicalPolicy_discrepancy_eq_local
-- name    : FD1D.HierarchicalPolicy.discrepancy_eq_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:53:46.965618+00:00
-- url     : https://prove2.me/theorems/c42d3fae-ec62-455c-9295-db48a1c35a72
-- title:
--   Hierarchical Policy: discrepancy eq local
-- statement:
--   The Hierarchical Policy construction uses the discrepancy eq local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L279-L290
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L279-L290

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

theorem FD1D.HierarchicalPolicy.discrepancy_eq_local (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (d : ℕ) (hdL : d < L)
    (v : DyadicNode d) :
    discrepancy I a d v =
      t a (intervalMass d v) (hazard I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v)) := by sorry
