-- Prove2me | Theorems.hex_6b.hex_b2.Thm_Dipath_subparam_range
-- name    : Dipath.subparam_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:05.545809+00:00
-- url     : https://prove2.me/theorems/6bb2d546-9c03-5c79-bcc9-de61d58146cd
-- title:
--   Dipath: subparam range
-- statement:
--   The Dipath construction uses the subparam range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L260-L261
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L260-L261

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath
set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)

theorem Dipath.subparam_range (γ : Dipath x y) (f : D(I, I)) :
  range (γ.subparam f) ⊆ range γ := by sorry
