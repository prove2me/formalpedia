-- Prove2me | Theorems.hex_6f.hex_7a.Thm_SubAddEnt_condExpExceptCoord_mul_log_ge_at
-- name    : SubAddEnt.condExpExceptCoord_mul_log_ge_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:30.590122+00:00
-- url     : https://prove2.me/theorems/6f7a8626-dcfc-56c7-8424-940ba13c15a1
-- title:
--   Sub Add Ent: cond Exp Except Coord mul log ge at
-- statement:
--   Conditional Jensen: E^{(i)}[φ(f)] ≥ φ(E^{(i)}[f]) for φ(t) = t log t.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L64-L81
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L64-L81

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

theorem SubAddEnt.condExpExceptCoord_mul_log_ge_at (i : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_nn_slice : ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i)) :
    condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x) ≤
    condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x := by sorry
