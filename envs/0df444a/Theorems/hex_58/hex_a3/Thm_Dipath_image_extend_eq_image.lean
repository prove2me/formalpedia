-- Prove2me | Theorems.hex_58.hex_a3.Thm_Dipath_image_extend_eq_image
-- name    : Dipath.image_extend_eq_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:04.325828+00:00
-- url     : https://prove2.me/theorems/58a3d5c2-7692-5af5-99a5-187b960685b3
-- title:
--   Dipath: image extend eq image
-- statement:
--   The Dipath construction uses the image extend eq image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L123-L145
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L123-L145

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

theorem Dipath.image_extend_eq_image (γ : Dipath x y) (a b : I) : γ.extend '' Icc ↑a ↑b = γ '' Icc a b := by sorry
