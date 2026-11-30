-- Prove2me | Theorems.hex_96.hex_9d.Thm_SplitProperties_firstPart_image
-- name    : SplitProperties.firstPart_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:44.446729+00:00
-- url     : https://prove2.me/theorems/969dc47f-e60c-587e-bbac-a4346b31107e
-- title:
--   Split Properties: first Part image
-- statement:
--   The Split Properties construction uses the first Part image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L51-L88
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L51-L88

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

theorem SplitProperties.firstPart_image (γ : Dipath x₀ x₁) (T a b : I) (h_ab : a ≤ b):
    (FirstPart γ T) '' Icc a b = γ '' Icc (T * a) (T * b) := by sorry
