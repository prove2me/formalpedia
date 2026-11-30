-- Prove2me | Theorems.hex_5a.hex_96.Thm_Auto_intervalIntegral_re
-- name    : Auto.intervalIntegral_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:37:40.445433+00:00
-- url     : https://prove2.me/theorems/5a96f1a4-f98e-5ab2-adff-3da8ccb392cb
-- title:
--   Auto: interval Integral re
-- statement:
--   Real part commutes with the interval integral.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1462-L1466
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1462-L1466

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

theorem Auto.intervalIntegral_re {G : ℝ → ℂ} (h : IntervalIntegrable G volume 0 1) :
    (∫ θ in (0:ℝ)..1, (G θ).re) = (∫ θ in (0:ℝ)..1, G θ).re := by sorry
