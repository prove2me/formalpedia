-- Prove2me | Theorems.hex_b9.hex_f2.Thm_DirectedMap_DihomotopyWith_trans_apply
-- name    : DirectedMap.DihomotopyWith.trans_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:53.275209+00:00
-- url     : https://prove2.me/theorems/b9f28143-8c59-5624-8110-fcf5384b18f4
-- title:
--   Dihomotopy With: trans apply
-- statement:
--   The Dihomotopy With construction uses the trans apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L563-L569
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L563-L569

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.DihomotopyWith
variable {P : D(X, Y) → Prop}

theorem DirectedMap.DihomotopyWith.trans_apply {f₀ f₁ f₂ : D(X, Y)} (F : DihomotopyWith f₀ f₁ P) (G : DihomotopyWith f₁ f₂ P)
  (x : I × X) : (F.trans G) x =
  if h : (x.1 : ℝ) ≤ 1/2 then
    F (⟨2 * x.1, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.1.2.1, h⟩⟩, x.2)
  else
    G (⟨2 * x.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.1.2.2⟩⟩, x.2) := by sorry
