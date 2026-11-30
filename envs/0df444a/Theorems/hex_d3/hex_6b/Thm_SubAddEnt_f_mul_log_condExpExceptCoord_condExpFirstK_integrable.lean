-- Prove2me | Theorems.hex_d3.hex_6b.Thm_SubAddEnt_f_mul_log_condExpExceptCoord_condExpFirstK_integrable
-- name    : SubAddEnt.f_mul_log_condExpExceptCoord_condExpFirstK_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:49.771949+00:00
-- url     : https://prove2.me/theorems/d36bba56-46e5-5dde-becf-c4b5bce0ec60
-- title:
--   Sub Add Ent: f mul log cond Exp Except Coord cond Exp First K integrable
-- statement:
--   Integrability of f * log(E^{(i)}[T_{i+1}]) where T_{i+1} = condExpFirstK (i+1) f.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L713-L730
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L713-L730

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

theorem SubAddEnt.f_mul_log_condExpExceptCoord_condExpFirstK_integrable (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[μˢ] f) (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => f x *
        log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) μˢ := by sorry
