-- Prove2me | Theorems.hex_84.hex_e6.Thm_P2M_SubAddEnt_condEntExceptCoord_integrable__59cb489b0a52
-- name    : P2M_SubAddEnt_condEntExceptCoord_integrable__59cb489b0a52
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:40.339971+00:00
-- url     : https://prove2.me/theorems/84e6ae0e-135e-574b-9cfd-0275592dbf26
-- title:
--   P2 M Sub Add Ent cond Ent Except Coord integrable  59cb489b0a52: P2 M Sub Add Ent cond Ent Except Coord integrable  59cb489b0a52
-- statement:
--   The conditional entropy is integrable when f and f log f are integrable
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L290-L300
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean#L290-L300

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

theorem P2M_SubAddEnt_condEntExceptCoord_integrable__59cb489b0a52 (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ)
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) μˢ) :
    Integrable (condEntExceptCoord (μs := μs) i f) μˢ := by sorry

alias «SubAddEnt».«condEntExceptCoord_integrable'» := P2M_SubAddEnt_condEntExceptCoord_integrable__59cb489b0a52
