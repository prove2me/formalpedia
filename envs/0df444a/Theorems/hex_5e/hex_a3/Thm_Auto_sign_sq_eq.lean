-- Prove2me | Theorems.hex_5e.hex_a3.Thm_Auto_sign_sq_eq
-- name    : Auto.sign_sq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:35:34.542013+00:00
-- url     : https://prove2.me/theorems/5ea31e54-74c8-50d5-920f-348e26d8a01e
-- title:
--   Auto: sign sq eq
-- statement:
--   The Auto construction uses the sign sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1930-L1939
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1930-L1939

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

theorem Auto.sign_sq_eq {N : ℕ} (i j : Fin N) :
    ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 = if i = j then 0 else 1 := by sorry
