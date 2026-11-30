-- Prove2me | Theorems.hex_a9.hex_81.Thm_SubAddEnt_ae_nonneg_slice_of_ae_nonneg
-- name    : SubAddEnt.ae_nonneg_slice_of_ae_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:19.454986+00:00
-- url     : https://prove2.me/theorems/a981e88e-ee47-5f55-868f-51ecbedb1157
-- title:
--   Sub Add Ent: ae nonneg slice of ae nonneg
-- statement:
--   A.e. nonnegativity of slice functions from global nonnegativity
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L163-L196
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L163-L196

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem SubAddEnt.ae_nonneg_slice_of_ae_nonneg (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[μˢ] f) :
    ∀ᵐ x ∂μˢ, ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y) := by sorry
