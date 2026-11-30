-- Prove2me | Theorems.hex_a7.hex_81.Thm_SubAddEnt_condExpExceptCoord_mul_log_integrable
-- name    : SubAddEnt.condExpExceptCoord_mul_log_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:36.950409+00:00
-- url     : https://prove2.me/theorems/a78133d2-089f-5672-9cbb-d0866b15ff71
-- title:
--   Sub Add Ent: cond Exp Except Coord mul log integrable
-- statement:
--   Integrability of E^{(i)}[f] · log(E^{(i)}[f]) via Jensen's inequality.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L207-L272
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L207-L272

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

theorem SubAddEnt.condExpExceptCoord_mul_log_integrable (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                         log (condExpExceptCoord (μs := μs) i f x)) μˢ := by sorry
