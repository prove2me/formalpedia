-- Prove2me | Theorems.hex_52.hex_dc.Thm_GlobalTheory_T_exists_integer_fixedField_trace_eq_sq_mul_of_ax
-- name    : GlobalTheory.T.exists_integer_fixedField_trace_eq_sq_mul_of_ax
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:40:16.591522+00:00
-- url     : https://prove2.me/theorems/52dcecad-c4e7-5663-a5c6-09842a4b5047
-- title:
--   T: exists integer fixed Field trace eq sq mul of ax
-- statement:
--   The T construction uses the exists integer fixed Field trace eq sq mul of ax property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegerFixedFieldTraceEqSqMulOfAxStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegerFixedFieldTraceEqSqMulOfAxStatement.lean#L6-L7

import Mathlib
import Definitions.hex_aa.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerFixedFieldTraceEqSqMulOfAx
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_6d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerFixedFieldTraceEqSqMulOfAxStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integer_fixedField_trace_eq_sq_mul_of_ax : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p r : ℕ) (x : L) (a : (L ≃ₐ[F] L) → ℤ) (J : Subgroup (L ≃ₐ[F] L)) [J.Normal] (σ₁ : L ≃ₐ[F] L) (c : ℤ), (p : L) ≠ 0 → AxIn F L p → (∀ σ : L ≃ₐ[F] L, ∃ z ∈ 𝒪[L], σ x - x = (a σ : L) + (p : L) ^ r * z) → (∀ σ ∈ J, (p : ℤ) ^ r ∣ a σ) → c * (p : ℤ) ^ r = (J.index : ℤ) * a σ₁ → ∃ z : 𝒪[↥(IntermediateField.fixedField J)], Algebra.trace F ↥(IntermediateField.fixedField J) (z : ↥(IntermediateField.fixedField J)) = (p : F) ^ 2 * (c : F) := by sorry
