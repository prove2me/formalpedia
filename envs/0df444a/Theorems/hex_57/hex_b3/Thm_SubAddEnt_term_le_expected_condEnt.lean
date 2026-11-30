-- Prove2me | Theorems.hex_57.hex_b3.Thm_SubAddEnt_term_le_expected_condEnt
-- name    : SubAddEnt.term_le_expected_condEnt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:51.333132+00:00
-- url     : https://prove2.me/theorems/57b31ebe-dff6-57e1-a17a-2a090025ad4b
-- title:
--   Sub Add Ent: term le expected cond Ent
-- statement:
--   The integral of f * (log E_{i+1}[f] - log E_i[f]) is bounded by E[Ent^{(i)}(f)].
--
--       This follows from applying entropy duality on each slice (fixing all coords except i).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L1033-L1258
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L1033-L1258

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

theorem SubAddEnt.term_le_expected_condEnt (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    ∫ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                log (condExpFirstK (μs := μs) i.castSucc f x)) ∂μˢ ≤
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ := by sorry
