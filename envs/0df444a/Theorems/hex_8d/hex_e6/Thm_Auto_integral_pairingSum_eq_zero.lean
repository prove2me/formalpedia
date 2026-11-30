-- Prove2me | Theorems.hex_8d.hex_e6.Thm_Auto_integral_pairingSum_eq_zero
-- name    : Auto.integral_pairingSum_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:26:30.857157+00:00
-- url     : https://prove2.me/theorems/8de62ce7-aae7-56e2-91c6-83f5e0710d1c
-- title:
--   Auto: integral pairing Sum eq zero
-- statement:
--   **The pairing sum of any quadruple of distinct indices integrates to zero.** The
--   expression is invariant under permutations of the quadruple, so the sorted case suffices.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L916-L922
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L916-L922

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

theorem Auto.integral_pairingSum_eq_zero {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ x, pairingSum f i j k l x ∂μ = 0 := by sorry
