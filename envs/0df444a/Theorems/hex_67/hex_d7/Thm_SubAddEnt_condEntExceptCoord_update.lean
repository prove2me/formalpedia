-- Prove2me | Theorems.hex_67.hex_d7.Thm_SubAddEnt_condEntExceptCoord_update
-- name    : SubAddEnt.condEntExceptCoord_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:03.999525+00:00
-- url     : https://prove2.me/theorems/67d71ba7-cb8e-5e92-a36e-0445a05d6641
-- title:
--   Sub Add Ent: cond Ent Except Coord update
-- statement:
--   Conditional entropy is constant in coordinate i.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L54-L59
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L54-L59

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
omit [∀ (i : Fin n), IsProbabilityMeasure (μs i)]

theorem SubAddEnt.condEntExceptCoord_update (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (x : Fin n → Ω) (y : Ω) :
    condEntExceptCoord (μs := μs) i f (Function.update x i y) =
    condEntExceptCoord (μs := μs) i f x := by sorry
