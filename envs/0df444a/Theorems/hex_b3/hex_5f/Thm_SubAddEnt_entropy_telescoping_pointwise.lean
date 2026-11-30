-- Prove2me | Theorems.hex_b3.hex_5f.Thm_SubAddEnt_entropy_telescoping_pointwise
-- name    : SubAddEnt.entropy_telescoping_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:22.811189+00:00
-- url     : https://prove2.me/theorems/b35fa365-e25a-5f57-a641-17bf16f6dde5
-- title:
--   Sub Add Ent: entropy telescoping pointwise
-- statement:
--   **Pointwise Telescoping**: f·(log f - log(∫f)) = Σᵢ f·(log E_{i+1}[f] - log Eᵢ[f]).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L152-L191
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L152-L191

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem SubAddEnt.entropy_telescoping_pointwise (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    f x * (log (f x) - log (∫ z, f z ∂μˢ)) =
    ∑ i : Fin n, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                        log (condExpFirstK (μs := μs) i.castSucc f x)) := by sorry
