-- Prove2me | Theorems.hex_4d.hex_1c.Thm_SubAddEnt_integral_condExpExceptCoord_mul_log
-- name    : SubAddEnt.integral_condExpExceptCoord_mul_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:38.503339+00:00
-- url     : https://prove2.me/theorems/4d1c1237-2fcd-5558-ae14-5bbeaf81c34f
-- title:
--   Sub Add Ent: integral cond Exp Except Coord mul log
-- statement:
--   Tower property: ∫ E^{(i)}[f log f] dμ = ∫ f log f dμ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L279-L283
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L279-L283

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

theorem SubAddEnt.integral_condExpExceptCoord_mul_log (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    ∫ x, condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x ∂μˢ =
    ∫ x, f x * log (f x) ∂μˢ := by sorry
