-- Prove2me | Theorems.hex_5a.hex_c2.Thm_DirectedMap_DihomotopyRel_trans_apply
-- name    : DirectedMap.DihomotopyRel.trans_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:53.375184+00:00
-- url     : https://prove2.me/theorems/5ac2495d-97e7-5901-a323-417a9d432e51
-- title:
--   Dihomotopy Rel: trans apply
-- statement:
--   The Dihomotopy Rel construction uses the trans apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L654-L660
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L654-L660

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
open DirectedMap.DihomotopyRel
variable {f₀ f₁ f₂ : D(X, Y)} {S : Set X}

theorem DirectedMap.DihomotopyRel.trans_apply (F : DihomotopyRel f₀ f₁ S) (G : DihomotopyRel f₁ f₂ S)
  (x : I × X) : (F.trans G) x =
  if h : (x.1 : ℝ) ≤ 1/2 then
    F (⟨2 * x.1, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.1.2.1, h⟩⟩, x.2)
  else
    G (⟨2 * x.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.1.2.2⟩⟩, x.2) := by sorry
