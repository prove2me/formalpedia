-- Prove2me | Theorems.hex_c7.hex_2a.Thm_Dipath_Dihomotopy_hcomp_apply
-- name    : Dipath.Dihomotopy.hcomp_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:29:53.334327+00:00
-- url     : https://prove2.me/theorems/c72ae6d3-59a2-5c45-b9c2-ab26cf2f5073
-- title:
--   Dihomotopy: hcomp apply
-- statement:
--   The Dihomotopy construction uses the hcomp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L370-L376
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L370-L376

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
set_option autoImplicit true
universe u v
open unitIAux
open DirectedUnitInterval
open scoped unitInterval
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x y z : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {p₀ q₀ : Dipath x y} {p₁ q₁ : Dipath y z}

theorem Dipath.Dihomotopy.hcomp_apply (F : Dihomotopy p₀ q₀) (G : Dihomotopy p₁ q₁) (x : I × I) :
    F.hcomp G x =
      if h : (x.2 : ℝ) ≤ 1/2 then
        F.eval x.1 ⟨2 * x.2, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.2.2.1, h⟩⟩
      else
        G.eval x.1 ⟨2 * x.2 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.2.2.2⟩⟩ := by sorry
