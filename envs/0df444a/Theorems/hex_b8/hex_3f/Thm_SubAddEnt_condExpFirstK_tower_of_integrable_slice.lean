-- Prove2me | Theorems.hex_b8.hex_3f.Thm_SubAddEnt_condExpFirstK_tower_of_integrable_slice
-- name    : SubAddEnt.condExpFirstK_tower_of_integrable_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:37.821932+00:00
-- url     : https://prove2.me/theorems/b83f7219-98d3-5e3b-979c-ff5fe5aa6a23
-- title:
--   Sub Add Ent: cond Exp First K tower of integrable slice
-- statement:
--   Tower property (pointwise, when slice is integrable):
--       condExpFirstK k f x = condExpExceptCoord k (condExpFirstK (k+1) f) x
--
--       This version requires the slice at x to be integrable. For the a.e. version
--       (which is what's typically needed), see `condExpFirstK_tower_ae`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L454-L663
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L454-L663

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

theorem SubAddEnt.condExpFirstK_tower_of_integrable_slice (k : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_meas : Measurable f)
    (hslice : Integrable (fun y => f (fun j => if j.val < k.val then x j else y j)) μˢ) :
    condExpFirstK (μs := μs) k.castSucc f x =
    condExpExceptCoord (μs := μs) k (condExpFirstK (μs := μs) k.succ f) x := by sorry
