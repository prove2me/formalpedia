-- Prove2me | Theorems.hex_bb.hex_32.Thm_SplitProperties_firstPart_range
-- name    : SplitProperties.firstPart_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:19.660802+00:00
-- url     : https://prove2.me/theorems/bb32baea-e729-5be1-93a2-7d73f4cee5b8
-- title:
--   Split Properties: first Part range
-- statement:
--   The Split Properties construction uses the first Part range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L90-L93
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L90-L93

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

theorem SplitProperties.firstPart_range (γ : Dipath x₀ x₁) (T : I) :
    range (FirstPart γ T) = (γ '' Icc 0 T) := by sorry
