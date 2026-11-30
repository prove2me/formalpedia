-- Prove2me | Theorems.hex_d8.hex_eb.Thm_Dipath_Dihomotopy_hcomp_half
-- name    : Dipath.Dihomotopy.hcomp_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:29:52.423137+00:00
-- url     : https://prove2.me/theorems/d8eb6cad-7627-5c40-aeaf-d07591437919
-- title:
--   Dihomotopy: hcomp half
-- statement:
--   The Dihomotopy construction uses the hcomp half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L378-L380
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L378-L380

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

theorem Dipath.Dihomotopy.hcomp_half (F : Dihomotopy p₀ q₀) (G : Dihomotopy p₁ q₁) (t : I) :
    F.hcomp G (t, ⟨1/2, by norm_num, by norm_num⟩) = y := by sorry
