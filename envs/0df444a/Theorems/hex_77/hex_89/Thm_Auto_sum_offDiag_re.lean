-- Prove2me | Theorems.hex_77.hex_89.Thm_Auto_sum_offDiag_re
-- name    : Auto.sum_offDiag_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:13.808839+00:00
-- url     : https://prove2.me/theorems/77891671-21f3-540b-9ab8-4dbd26d6986e
-- title:
--   Auto: sum off Diag re
-- statement:
--   The off-diagonal real parts assemble into `|∑ f_n|^2 - S^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1943-L1972
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1943-L1972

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

theorem Auto.sum_offDiag_re {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    (∑ i : Fin N, ∑ j : Fin N, (if i = j then (0:ℝ) else (f i x * conj (f j x)).re))
      = ‖∑ n, f n x‖ ^ 2 - sqFun f x ^ 2 := by sorry
