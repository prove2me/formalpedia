-- Prove2me | Theorems.hex_b6.hex_e8.Thm_FD1D_TreeSymmetry_stationary_lawInvariant_of_irreducible
-- name    : FD1D.TreeSymmetry.stationary_lawInvariant_of_irreducible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:45.105698+00:00
-- url     : https://prove2.me/theorems/b6e8bdba-5544-59a0-8c2e-d5c443cd41fc
-- title:
--   Tree Symmetry: stationary law Invariant of irreducible
-- statement:
--   The Tree Symmetry construction uses the stationary law Invariant of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1129-L1140
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1129-L1140

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.stationary_lawInvariant_of_irreducible
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {K : FiniteKernel α} {μ : FiniteLaw α} {e : Equiv.Perm α}
    (hirr : K.Irreducible) (hK : K.Equivariant e)
    (hμ : K.IsStationary μ) :
    FiniteKernel.LawInvariant μ e := by sorry
