-- Prove2me | Theorems.hex_96.hex_d4.Thm_SubAddEnt_condExpFirstK_last
-- name    : SubAddEnt.condExpFirstK_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:22.548133+00:00
-- url     : https://prove2.me/theorems/96d48fb5-ba2c-5442-b24d-e639317516ca
-- title:
--   Sub Add Ent: cond Exp First K last
-- statement:
--   E_n[f] = f (identity).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L141-L149
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L141-L149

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

theorem SubAddEnt.condExpFirstK_last (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpFirstK (μs := μs) (Fin.last n) f x = f x := by sorry
