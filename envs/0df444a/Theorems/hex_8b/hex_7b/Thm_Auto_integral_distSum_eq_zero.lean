-- Prove2me | Theorems.hex_8b.hex_7b.Thm_Auto_integral_distSum_eq_zero
-- name    : Auto.integral_distSum_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:30:00.411694+00:00
-- url     : https://prove2.me/theorems/8b7b32c4-e81c-5412-8c3c-02711f0e50e6
-- title:
--   Auto: integral dist Sum eq zero
-- statement:
--   **The distinct-quadruple sum has vanishing integral.** Averaging over the three
--   pairings reduces this to `integral_pairingSum_eq_zero`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L981-L1009
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L981-L1009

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

theorem Auto.integral_distSum_eq_zero {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) : ∫ x, distSum f x ∂μ = 0 := by sorry
