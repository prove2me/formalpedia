-- Prove2me | Theorems.hex_ae.hex_1e.Thm_Auto_signedSum_eq_integral
-- name    : Auto.signedSum_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:30:12.66445+00:00
-- url     : https://prove2.me/theorems/ae1ede6d-2747-568d-93f3-2c2aa60e6c8d
-- title:
--   Auto: signed Sum eq integral
-- statement:
--   **(2.7).** The signed row vector is recovered from the phase-modulated sum through the
--   truncated Hilbert kernel.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1118-L1151
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1118-L1151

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
omit [MeasurableSpace α]

theorem Auto.signedSum_eq_integral {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    signedSum f m x
      = -I * ∫ θ in (0:ℝ)..1, (hilbertKernel N θ : ℂ) * eZ (-(m : ℤ)) θ * phaseSum f θ x := by sorry
