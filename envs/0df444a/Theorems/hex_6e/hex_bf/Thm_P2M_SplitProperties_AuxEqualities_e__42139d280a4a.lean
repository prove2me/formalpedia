-- Prove2me | Theorems.hex_6e.hex_bf.Thm_P2M_SplitProperties_AuxEqualities_e__42139d280a4a
-- name    : P2M_SplitProperties_AuxEqualities_e__42139d280a4a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:14.75029+00:00
-- url     : https://prove2.me/theorems/6ebf22f4-3a2f-50ce-8663-d25e009f03ed
-- title:
--   P2 M Split Properties Aux Equalities e  42139d280a4a: P2 M Split Properties Aux Equalities e  42139d280a4a
-- statement:
--   The P2 M Split Properties Aux Equalities e  42139d280a4a construction uses the P2 M Split Properties Aux Equalities e  42139d280a4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L511-L515
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L511-L515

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

theorem P2M_SplitProperties_AuxEqualities_e__42139d280a4a (n : ℕ) (t : I) :
    ((↑n + ↑n + 1 + 1 + 1 : ℝ) / (↑n + ↑n + 1 + 1 + 1 + 1) * ((↑t + ↑n + ↑n + 1 + 1) / (↑n + ↑n + 1 + 1 + 1))) =
    (↑t + ↑n + ↑n + 1 + 1) / (↑n + ↑n + 1 + 1 + 1 + 1) := by sorry

alias «SplitProperties».«AuxEqualities».«e₄» := P2M_SplitProperties_AuxEqualities_e__42139d280a4a
