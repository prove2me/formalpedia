-- Prove2me | Theorems.hex_8b.hex_25.Thm_SubAddEnt_condEntExceptCoord_nonneg_at
-- name    : SubAddEnt.condEntExceptCoord_nonneg_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:15.589631+00:00
-- url     : https://prove2.me/theorems/8b2541af-6c7d-5d91-a0ea-7295b682dd3f
-- title:
--   Sub Add Ent: cond Ent Except Coord nonneg at
-- statement:
--   Pointwise nonnegativity of conditional entropy.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L94-L102
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L94-L102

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

theorem SubAddEnt.condEntExceptCoord_nonneg_at (i : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_nn_slice : ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i)) :
    0 ≤ condEntExceptCoord (μs := μs) i f x := by sorry
