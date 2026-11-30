-- Prove2me | Theorems.hex_d5.hex_c0.Thm_SplitProperties_firstPart_range_interval_coe
-- name    : SplitProperties.firstPart_range_interval_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:22.206684+00:00
-- url     : https://prove2.me/theorems/d5c08178-7bec-5d34-b874-d09acac8612a
-- title:
--   Split Properties: first Part range interval coe
-- statement:
--   The Split Properties construction uses the first Part range interval coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L99-L102
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L99-L102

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

theorem SplitProperties.firstPart_range_interval_coe (γ : Dipath x₀ x₁) {n : ℕ} (h : 0 < n):
    range (FirstPart γ (Fraction.ofPos h)) = γ.extend ''  Icc 0 (1/(↑n)) := by sorry
