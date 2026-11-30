-- Prove2me | Theorems.hex_62.hex_65.Thm_SubAddEnt_condExpExceptCoord_integrable
-- name    : SubAddEnt.condExpExceptCoord_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:19.203356+00:00
-- url     : https://prove2.me/theorems/6265d99f-326c-5089-8f09-d6d7a15e998a
-- title:
--   Sub Add Ent: cond Exp Except Coord integrable
-- statement:
--   The conditional expectation of f is integrable when f is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L118-L138
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L118-L138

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

theorem SubAddEnt.condExpExceptCoord_integrable (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f μˢ) :
    Integrable (condExpExceptCoord (μs := μs) i f) μˢ := by sorry
