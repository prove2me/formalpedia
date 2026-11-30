-- Prove2me | Theorems.hex_6c.hex_88.Thm_Auto_normSq_phaseSum
-- name    : Auto.normSq_phaseSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:30:20.413724+00:00
-- url     : https://prove2.me/theorems/6c883b84-ce8c-51f3-8325-289c552820ea
-- title:
--   Auto: norm Sq phase Sum
-- statement:
--   The bilinear expansion of `|P_N(θ)(x)|^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1470-L1484
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1470-L1484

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

theorem Auto.normSq_phaseSum {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    ‖phaseSum f θ x‖ ^ 2
      = ∑ n : Fin N, ∑ n' : Fin N,
          (eZ ((n : ℤ) - (n' : ℤ)) θ * (f n x * conj (f n' x))).re := by sorry
