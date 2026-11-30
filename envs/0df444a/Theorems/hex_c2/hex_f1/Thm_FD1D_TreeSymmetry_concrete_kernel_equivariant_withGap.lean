-- Prove2me | Theorems.hex_c2.hex_f1.Thm_FD1D_TreeSymmetry_concrete_kernel_equivariant_withGap
-- name    : FD1D.TreeSymmetry.concrete_kernel_equivariant_withGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:17.382275+00:00
-- url     : https://prove2.me/theorems/c2f10c12-8441-5464-b292-bd9973e02bbe
-- title:
--   Tree Symmetry: concrete kernel equivariant with Gap
-- statement:
--   The Tree Symmetry construction uses the concrete kernel equivariant with Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1078-L1085
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1078-L1085

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.concrete_kernel_equivariant_withGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwapWithGap v r hlevel) := by sorry
