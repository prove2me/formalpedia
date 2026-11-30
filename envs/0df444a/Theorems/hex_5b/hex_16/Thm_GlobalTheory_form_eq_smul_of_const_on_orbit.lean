-- Prove2me | Theorems.hex_5b.hex_16.Thm_GlobalTheory_form_eq_smul_of_const_on_orbit
-- name    : GlobalTheory.form_eq_smul_of_const_on_orbit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:00.074268+00:00
-- url     : https://prove2.me/theorems/5b16f40c-9167-4dcb-abe6-ee3dd57975f4
-- title:
--   Global Theory: form eq smul of const on orbit
-- statement:
--   The Global Theory construction uses the form eq smul of const on orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsometryApplyEqOfFormSubNeZero.lean#L33-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsometryApplyEqOfFormSubNeZero.lean#L33-L145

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

theorem GlobalTheory.form_eq_smul_of_const_on_orbit (A B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hA : ∀ x y, A y x = (starRingEnd ℂ) (A x y))
    (hB : ∀ x y, B y x = (starRingEnd ℂ) (B x y)) (x₀ : V) (e : ℂ) (he : e ≠ 0)
    (hnd : ∃ y, B x₀ y ≠ 0)
    (h : ∀ u : V →ₗ[ℂ] V, (∀ x y, B (u x) (u y) = B x y) → A (u x₀) (u x₀) = e) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ x y, A x y = (t : ℂ) * B x y := by sorry
