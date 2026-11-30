-- Prove2me | Theorems.hex_74.hex_6f.Thm_Auto_integrable_mul_of_sq
-- name    : Auto.integrable_mul_of_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:44:23.512755+00:00
-- url     : https://prove2.me/theorems/746fbf83-7d31-5b46-9e4e-9fb94810b4cf
-- title:
--   Auto: integrable mul of sq
-- statement:
--   A product of two real functions with integrable squares is integrable.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3072-L3080
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3072-L3080

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.integrable_mul_of_sq {μ : Measure α} {u v : α → ℝ}
    (hu : Integrable (fun x ↦ u x ^ 2) μ) (hv : Integrable (fun x ↦ v x ^ 2) μ)
    (hm : AEStronglyMeasurable (fun x ↦ u x * v x) μ) :
    Integrable (fun x ↦ u x * v x) μ := by sorry
