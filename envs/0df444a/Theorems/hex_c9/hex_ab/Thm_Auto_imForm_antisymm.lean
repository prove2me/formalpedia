-- Prove2me | Theorems.hex_c9.hex_ab.Thm_Auto_imForm_antisymm
-- name    : Auto.imForm_antisymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:21:06.951749+00:00
-- url     : https://prove2.me/theorems/c9abb0af-c668-56a5-b241-47490dbcc05c
-- title:
--   Auto: im Form antisymm
-- statement:
--   The Auto construction uses the im Form antisymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L434-L438
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L434-L438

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

theorem Auto.imForm_antisymm {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) :
    imForm f j i x = -imForm f i j x := by sorry
