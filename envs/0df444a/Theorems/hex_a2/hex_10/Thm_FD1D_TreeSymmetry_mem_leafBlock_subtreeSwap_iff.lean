-- Prove2me | Theorems.hex_a2.hex_10.Thm_FD1D_TreeSymmetry_mem_leafBlock_subtreeSwap_iff
-- name    : FD1D.TreeSymmetry.mem_leafBlock_subtreeSwap_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:04:57.345034+00:00
-- url     : https://prove2.me/theorems/a210b76d-5932-4ddb-a25e-5cffac702a9d
-- title:
--   Tree Symmetry: mem leaf Block subtree Swap iff
-- statement:
--   The Tree Symmetry construction uses the mem leaf Block subtree Swap iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L420-L441
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L420-L441

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.mem_leafBlock_subtreeSwap_iff
    {d n s : ℕ} (v : DyadicNode d) (hsn : s ≤ n)
    (u : DyadicNode ((d + 1) + s))
    (w : DyadicNode ((d + 1) + n)) :
    subtreeSwap v n w ∈
        leafBlock (show (d + 1) + s ≤ (d + 1) + n by omega)
          (subtreeSwap v s u) ↔
      w ∈ leafBlock (show (d + 1) + s ≤ (d + 1) + n by omega) u := by sorry
