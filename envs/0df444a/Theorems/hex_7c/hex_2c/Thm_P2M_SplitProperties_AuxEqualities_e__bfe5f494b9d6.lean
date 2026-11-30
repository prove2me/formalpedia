-- Prove2me | Theorems.hex_7c.hex_2c.Thm_P2M_SplitProperties_AuxEqualities_e__bfe5f494b9d6
-- name    : P2M_SplitProperties_AuxEqualities_e__bfe5f494b9d6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:18.217807+00:00
-- url     : https://prove2.me/theorems/7c2c26a0-e2e9-585f-9270-e5a280999a41
-- title:
--   P2 M Split Properties Aux Equalities e  bfe5f494b9d6: P2 M Split Properties Aux Equalities e  bfe5f494b9d6
-- statement:
--   The P2 M Split Properties Aux Equalities e  bfe5f494b9d6 construction uses the P2 M Split Properties Aux Equalities e  bfe5f494b9d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L531-L534
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L531-L534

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

theorem P2M_SplitProperties_AuxEqualities_e__bfe5f494b9d6 (n : ℕ) (r : ℝ) :
  (1 - (n + 1 + 1 : ℝ)⁻¹) * r + (n + 1 + 1 : ℝ)⁻¹ = ((n + 1) * r + 1) / (n + 1 + 1) := by sorry

alias «SplitProperties».«AuxEqualities».«e₆» := P2M_SplitProperties_AuxEqualities_e__bfe5f494b9d6
