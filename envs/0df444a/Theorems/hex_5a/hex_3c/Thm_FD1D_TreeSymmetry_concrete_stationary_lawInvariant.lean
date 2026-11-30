-- Prove2me | Theorems.hex_5a.hex_3c.Thm_FD1D_TreeSymmetry_concrete_stationary_lawInvariant
-- name    : FD1D.TreeSymmetry.concrete_stationary_lawInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:51.805065+00:00
-- url     : https://prove2.me/theorems/5a3c0add-8885-4f8d-a1cd-286e2fb61816
-- title:
--   Tree Symmetry: concrete stationary law Invariant
-- statement:
--   The Tree Symmetry construction uses the concrete stationary law Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1142-L1152
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1142-L1152

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.concrete_stationary_lawInvariant
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    {μ : FiniteLaw (InventoryState (DyadicNode L) m)}
    (hirr :
      (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).Irreducible)
    (hμ :
      (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    FiniteKernel.LawInvariant μ (inventorySwap hdL v) := by sorry
