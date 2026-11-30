-- Prove2me | Theorems.hex_c8.hex_42.Thm_SubAddEnt_integrable_update_slice
-- name    : SubAddEnt.integrable_update_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:42.756464+00:00
-- url     : https://prove2.me/theorems/c842d53d-bf45-5ef7-8eb3-cf05b3ba28c0
-- title:
--   Sub Add Ent: integrable update slice
-- statement:
--   Helper: if f is integrable over the product, slices are integrable
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L141-L160
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L141-L160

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

theorem SubAddEnt.integrable_update_slice (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f μˢ) :
    ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y)) (μs i) := by sorry
