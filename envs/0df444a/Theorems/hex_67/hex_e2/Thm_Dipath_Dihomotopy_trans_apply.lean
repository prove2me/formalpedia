-- Prove2me | Theorems.hex_67.hex_e2.Thm_Dipath_Dihomotopy_trans_apply
-- name    : Dipath.Dihomotopy.trans_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:29:49.883997+00:00
-- url     : https://prove2.me/theorems/67e25dd4-59ac-5ad4-98c3-07a532e5d341
-- title:
--   Dihomotopy: trans apply
-- statement:
--   The Dihomotopy construction uses the trans apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L129-L135
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L129-L135

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Theorems.hex_5a.hex_c2.Thm_DirectedMap_DihomotopyRel_trans_apply
import Theorems.hex_b9.hex_f2.Thm_DirectedMap_DihomotopyWith_trans_apply
import Theorems.hex_dd.hex_dc.Thm_DirectedMap_Dihomotopy_trans_apply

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
variable {p₀ p₁ p₂ : Dipath x y}

theorem Dipath.Dihomotopy.trans_apply (F : Dihomotopy p₀ p₁) (G : Dihomotopy p₁ p₂) (x : I × I) :
  (F.trans G) x =
    if h : (x.1 : ℝ) ≤ 1/2 then
      F (⟨2 * x.1, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.1.2.1, h⟩⟩, x.2)
    else
      G (⟨2 * x.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.1.2.2⟩⟩, x.2) := by sorry
