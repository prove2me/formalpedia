-- Prove2me | Theorems.hex_90.hex_98.Thm_Dipath_Dihomotopic_hpath_hext
-- name    : Dipath.Dihomotopic.hpath_hext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:30:09.001276+00:00
-- url     : https://prove2.me/theorems/90988f5d-295a-52b9-9266-1396e35c1cb0
-- title:
--   Dihomotopic: hpath hext
-- statement:
--   The Dihomotopic construction uses the hpath hext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L708-L717
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L708-L717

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
open Dipath.Dihomotopic
attribute [local instance] Dihomotopic.setoid

theorem Dipath.Dihomotopic.hpath_hext {x₀ x₁ x₂ x₃ : X} {p₁ : Dipath x₀ x₁} {p₂ : Dipath x₂ x₃} (hp : ∀ t, p₁ t = p₂ t) :
    @HEq (Dipath.Dihomotopic.Quotient _ _) ⟦p₁⟧ (Dipath.Dihomotopic.Quotient _ _) ⟦p₂⟧ := by sorry
