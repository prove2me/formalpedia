-- Prove2me | Theorems.hex_8e.hex_08.Thm_Auto_integral_pairingSum_of_sorted
-- name    : Auto.integral_pairingSum_of_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:08.518129+00:00
-- url     : https://prove2.me/theorems/8e0814b1-e29a-5a60-a3b0-a261cd4ed56b
-- title:
--   Auto: integral pairing Sum of sorted
-- statement:
--   On a sorted quadruple the pairing sum integrates to zero: this is exactly hypothesis
--   (1.2) read through the quartic identity.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L886-L912
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L886-L912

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

theorem Auto.integral_pairingSum_of_sorted {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) {i j k l : Fin N}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ∫ x, pairingSum f i j k l x ∂μ = 0 := by sorry
