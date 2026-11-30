-- Prove2me | Theorems.hex_75.hex_6b.Thm_SplitProperties_firstPart_eq_of_split_point_eq
-- name    : SplitProperties.firstPart_eq_of_split_point_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:01.765084+00:00
-- url     : https://prove2.me/theorems/756bdb8d-ebb9-59b0-acb2-18c149fc7185
-- title:
--   Split Properties: first Part eq of split point eq
-- statement:
--   The Split Properties construction uses the first Part eq of split point eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L32-L33
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L32-L33

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties

theorem SplitProperties.firstPart_eq_of_split_point_eq (γ : Dipath x₀ x₁) {T T' : I} (hT : T = T') :
  (FirstPart γ T) = (FirstPart γ T').cast rfl (congr_arg γ hT) := by sorry
