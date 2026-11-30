-- Prove2me | Theorems.hex_89.hex_45.Thm_P2M_GlobalTheory_T_exists_clopen_integral_of_smooth_over_field__20da5222045a
-- name    : P2M_GlobalTheory_T_exists_clopen_integral_of_smooth_over_field__20da5222045a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:02:40.185998+00:00
-- url     : https://prove2.me/theorems/8945d0d1-bab1-4a86-bb3a-bd565336d0ad
-- title:
--   P2 M Global Theory T exists clopen integral of smooth over field  20da5222045a: P2 M Global Theory T exists clopen integral of smooth over field  20da5222045a
-- statement:
--   The P2 M Global Theory T exists clopen integral of smooth over field  20da5222045a construction uses the P2 M Global Theory T exists clopen integral of smooth over field  20da5222045a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClopenIntegralOfSmoothOverFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClopenIntegralOfSmoothOverFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ec.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClopenIntegralOfSmoothOverField
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_0c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClopenIntegralOfSmoothOverFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_clopen_integral_of_smooth_over_field__20da5222045a : ∀ (F : Type) [Field F] (Z : Scheme.{0}) (q : Z ⟶ Sp F), Smooth q → ∀ z : Z, ∃ (W' : Scheme.{0}) (j : W' ⟶ Z), IsClosedImmersion j ∧ IsOpenImmersion j ∧ IsIntegral W' ∧ z ∈ Set.range j := by sorry

alias «GlobalTheory».«T».«exists_clopen_integral_of_smooth_over_field'» := P2M_GlobalTheory_T_exists_clopen_integral_of_smooth_over_field__20da5222045a
