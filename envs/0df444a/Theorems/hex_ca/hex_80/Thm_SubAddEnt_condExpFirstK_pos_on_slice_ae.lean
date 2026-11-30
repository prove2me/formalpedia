-- Prove2me | Theorems.hex_ca.hex_80.Thm_SubAddEnt_condExpFirstK_pos_on_slice_ae
-- name    : SubAddEnt.condExpFirstK_pos_on_slice_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:42.573415+00:00
-- url     : https://prove2.me/theorems/ca801b15-c33c-5605-929b-58041644427c
-- title:
--   Sub Add Ent: cond Exp First K pos on slice ae
-- statement:
--   For a.e. slice x, if Y(y) > 0 then T'(y) = condExpFirstK ... > 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L850-L1024
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L850-L1024

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem SubAddEnt.condExpFirstK_pos_on_slice_ae (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[μˢ] f) (hf_int : Integrable f μˢ) :
    ∀ᵐ x ∂μˢ, ∀ᵐ y ∂(μs i), 0 < f (Function.update x i y) →
      0 < condExpFirstK (μs := μs) i.succ f (Function.update x i y) := by sorry
