-- Prove2me | Theorems.hex_69.hex_58.Thm_SubAddEnt_condExpExceptCoord_nonneg_ae
-- name    : SubAddEnt.condExpExceptCoord_nonneg_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:36.055785+00:00
-- url     : https://prove2.me/theorems/6958f650-2729-5e01-a7d8-adc79fe3be99
-- title:
--   Sub Add Ent: cond Exp Except Coord nonneg ae
-- statement:
--   E^{(i)}[f] ≥ 0 a.e. when f ≥ 0 a.e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L199-L204
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L199-L204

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

theorem SubAddEnt.condExpExceptCoord_nonneg_ae (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[μˢ] f) :
    0 ≤ᵐ[μˢ] condExpExceptCoord (μs := μs) i f := by sorry
