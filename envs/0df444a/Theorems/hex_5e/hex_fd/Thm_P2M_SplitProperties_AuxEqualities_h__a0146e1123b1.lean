-- Prove2me | Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
-- name    : P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:26.039521+00:00
-- url     : https://prove2.me/theorems/5efd7199-8169-5f22-9882-7cf29734e2be
-- title:
--   P2 M Split Properties Aux Equalities h  a0146e1123b1: P2 M Split Properties Aux Equalities h  a0146e1123b1
-- statement:
--   The P2 M Split Properties Aux Equalities h  a0146e1123b1 construction uses the P2 M Split Properties Aux Equalities h  a0146e1123b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L480-L480
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L480-L480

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

theorem P2M_SplitProperties_AuxEqualities_h__a0146e1123b1 (n : ℕ) : 0 ≤ (n : ℝ) := by sorry

alias «SplitProperties».«AuxEqualities».«h₂» := P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
