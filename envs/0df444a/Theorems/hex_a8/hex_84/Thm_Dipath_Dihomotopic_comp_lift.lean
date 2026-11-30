-- Prove2me | Theorems.hex_a8.hex_84.Thm_Dipath_Dihomotopic_comp_lift
-- name    : Dipath.Dihomotopic.comp_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:29:47.188488+00:00
-- url     : https://prove2.me/theorems/a884fd96-e4a8-53fd-b09a-55c01e7cbe2d
-- title:
--   Dihomotopic: comp lift
-- statement:
--   The Dihomotopic construction uses the comp lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L692-L692
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L692-L692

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

theorem Dipath.Dihomotopic.comp_lift (P₀ : Dipath x y) (P₁ : Dipath y z) : ⟦P₀.trans P₁⟧ = Quotient.comp ⟦P₀⟧ ⟦P₁⟧ := by sorry
