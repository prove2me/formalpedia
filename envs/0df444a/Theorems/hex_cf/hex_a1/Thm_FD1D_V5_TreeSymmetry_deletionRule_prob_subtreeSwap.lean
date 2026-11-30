-- Prove2me | Theorems.hex_cf.hex_a1.Thm_FD1D_V5_TreeSymmetry_deletionRule_prob_subtreeSwap
-- name    : FD1D.V5.TreeSymmetry.deletionRule_prob_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:15.377395+00:00
-- url     : https://prove2.me/theorems/cfa1d8b7-b1eb-57df-acb2-516be43ec37d
-- title:
--   Tree Symmetry: deletion Rule prob subtree Swap
-- statement:
--   The Tree Symmetry construction uses the deletion Rule prob subtree Swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L405-L420
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L405-L420

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.deletionRule_prob_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (w : DyadicNode ((d + 1) + n)) :
    (Dynamics.deletionRule a ha hm).prob
        (inventoryPerm (subtreeSwap v n) x) (subtreeSwap v n w) =
      (Dynamics.deletionRule a ha hm).prob x w := by sorry
