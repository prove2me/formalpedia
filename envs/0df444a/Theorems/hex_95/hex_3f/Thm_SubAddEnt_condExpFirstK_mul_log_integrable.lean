-- Prove2me | Theorems.hex_95.hex_3f.Thm_SubAddEnt_condExpFirstK_mul_log_integrable
-- name    : SubAddEnt.condExpFirstK_mul_log_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:37.286769+00:00
-- url     : https://prove2.me/theorems/953fa2f5-9471-5cbe-9dd3-de1ba463199d
-- title:
--   Sub Add Ent: cond Exp First K mul log integrable
-- statement:
--   Integrability of T * log(T) where T = condExpFirstK k f.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L211-L308
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L211-L308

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

theorem SubAddEnt.condExpFirstK_mul_log_integrable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => condExpFirstK (μs := μs) k f x *
                         log (condExpFirstK (μs := μs) k f x)) μˢ := by sorry
