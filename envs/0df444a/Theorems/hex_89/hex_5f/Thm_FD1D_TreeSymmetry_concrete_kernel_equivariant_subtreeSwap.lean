-- Prove2me | Theorems.hex_89.hex_5f.Thm_FD1D_TreeSymmetry_concrete_kernel_equivariant_subtreeSwap
-- name    : FD1D.TreeSymmetry.concrete_kernel_equivariant_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:51.420725+00:00
-- url     : https://prove2.me/theorems/895f9d6d-7ec8-4105-acfd-acf26545523d
-- title:
--   Tree Symmetry: concrete kernel equivariant subtree Swap
-- statement:
--   The Tree Symmetry construction uses the concrete kernel equivariant subtree Swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1067-L1076
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1067-L1076

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.concrete_kernel_equivariant_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (HierarchicalDynamics.kernel
        (L := (d + 1) + n) (m := m) a ha hm).Equivariant
      (inventoryPerm (subtreeSwap v n)) := by sorry
