-- Prove2me | Theorems.hex_99.hex_61.Thm_SplitProperties_secondPart_eq_of_split_point_eq
-- name    : SplitProperties.secondPart_eq_of_split_point_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:08.623553+00:00
-- url     : https://prove2.me/theorems/9961fe94-e141-5d9f-bdd0-17ccf96392b8
-- title:
--   Split Properties: second Part eq of split point eq
-- statement:
--   The Split Properties construction uses the second Part eq of split point eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L35-L36
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L35-L36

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

theorem SplitProperties.secondPart_eq_of_split_point_eq (γ : Dipath x₀ x₁) {T T' : I} (hT : T = T') :
  (SecondPart γ T) = (SecondPart γ T').cast (congr_arg γ hT) rfl := by sorry
