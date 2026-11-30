-- Prove2me | Theorems.hex_d0.hex_62.Thm_Auto_natAbs_sub_lt
-- name    : Auto.natAbs_sub_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:36:09.607408+00:00
-- url     : https://prove2.me/theorems/d062f17d-4cc7-5ef3-a0a0-e8fcb8135e45
-- title:
--   Auto: nat Abs sub lt
-- statement:
--   The Auto construction uses the nat Abs sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2126-L2129
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2126-L2129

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

theorem Auto.natAbs_sub_lt {N : ℕ} (i j : Fin N) : ((i : ℤ) - (j : ℤ)).natAbs < N := by sorry
