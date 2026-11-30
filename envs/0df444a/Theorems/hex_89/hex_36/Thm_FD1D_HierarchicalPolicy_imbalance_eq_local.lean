-- Prove2me | Theorems.hex_89.hex_36.Thm_FD1D_HierarchicalPolicy_imbalance_eq_local
-- name    : FD1D.HierarchicalPolicy.imbalance_eq_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:42.753167+00:00
-- url     : https://prove2.me/theorems/8936f36e-7680-4964-8a12-f0e4ffedeb89
-- title:
--   Hierarchical Policy: imbalance eq local
-- statement:
--   The Hierarchical Policy construction uses the imbalance eq local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L435-L447
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L435-L447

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

theorem FD1D.HierarchicalPolicy.imbalance_eq_local (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (d : ℕ) (hdL : d < L)
    (v : DyadicNode d) :
    imbalance I a d v =
      b a (hazard I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v)) := by sorry
