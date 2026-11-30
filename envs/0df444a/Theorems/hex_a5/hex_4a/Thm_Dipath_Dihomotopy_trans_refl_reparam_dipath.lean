-- Prove2me | Theorems.hex_a5.hex_4a.Thm_Dipath_Dihomotopy_trans_refl_reparam_dipath
-- name    : Dipath.Dihomotopy.trans_refl_reparam_dipath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:25.130134+00:00
-- url     : https://prove2.me/theorems/a54a00e0-d54f-5af4-9ef2-3bb653198426
-- title:
--   Dihomotopy: trans refl reparam dipath
-- statement:
--   The Dihomotopy construction uses the trans refl reparam dipath property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/trans_refl.lean#L54-L60
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/trans_refl.lean#L54-L60

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext

set_option autoImplicit true
open DirectedSpace DirectedMap
open scoped unitInterval
universe u v
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x₀ x₁ : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
open Path.Homotopy

theorem Dipath.Dihomotopy.trans_refl_reparam_dipath (p : Dipath x₀ x₁) : p.trans (Dipath.refl x₁) =
    p.reparam TransReflReparamAuxMap (Subtype.ext transReflReparamAux_zero)
      (Subtype.ext transReflReparamAux_one) := by sorry
