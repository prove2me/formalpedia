-- Prove2me | Theorems.hex_77.hex_e8.Thm_GlobalTheory_exists_isometry_apply_eq_of_form_sub_ne_zero
-- name    : GlobalTheory.exists_isometry_apply_eq_of_form_sub_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:37.434528+00:00
-- url     : https://prove2.me/theorems/77e8df49-9bd2-4ca1-ae7b-346e14a8fd68
-- title:
--   Global Theory: exists isometry apply eq of form sub ne zero
-- statement:
--   The Global Theory construction uses the exists isometry apply eq of form sub ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsometryApplyEqOfFormSubNeZero.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsometryApplyEqOfFormSubNeZero.lean#L10-L31

import Mathlib
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal
open GlobalTheory
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.exists_isometry_apply_eq_of_form_sub_ne_zero (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hB : ∀ x y, B y x = (starRingEnd ℂ) (B x y)) (x₀ v : V) (hv : B v v = B x₀ x₀)
    (hc : B x₀ (x₀ - v) ≠ 0) :
    ∃ u : V →ₗ[ℂ] V, (∀ x y, B (u x) (u y) = B x y) ∧ u x₀ = v := by sorry
