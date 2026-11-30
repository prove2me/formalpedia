-- Prove2me | Theorems.hex_5d.hex_85.Thm_P2M_SplitProperties_AuxEqualities_e__3ba05f6d853b
-- name    : P2M_SplitProperties_AuxEqualities_e__3ba05f6d853b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:11.62588+00:00
-- url     : https://prove2.me/theorems/5d856d42-796b-5c30-8a49-838af88d8dc1
-- title:
--   P2 M Split Properties Aux Equalities e  3ba05f6d853b: P2 M Split Properties Aux Equalities e  3ba05f6d853b
-- statement:
--   The P2 M Split Properties Aux Equalities e  3ba05f6d853b construction uses the P2 M Split Properties Aux Equalities e  3ba05f6d853b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L493-L497
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L493-L497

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
variable {x₂ : X}
open SplitProperties.AuxEqualities

theorem P2M_SplitProperties_AuxEqualities_e__3ba05f6d853b (n : ℕ) (t : I) :
    (1 - (n + 1 : ℝ) / (↑n + 1 + 1)) * ↑t + (↑n + 1) / (↑n + 1 + 1) =
    ((t : ℝ) + ↑n + 1) / (↑n + 1 + 1) := by sorry

alias «SplitProperties».«AuxEqualities».«e₁» := P2M_SplitProperties_AuxEqualities_e__3ba05f6d853b
