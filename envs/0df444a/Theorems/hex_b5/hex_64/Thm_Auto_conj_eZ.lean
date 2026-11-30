-- Prove2me | Theorems.hex_b5.hex_64.Thm_Auto_conj_eZ
-- name    : Auto.conj_eZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:51.254497+00:00
-- url     : https://prove2.me/theorems/b56420e5-af03-5fd0-a675-c7c660d22907
-- title:
--   Auto: conj e Z
-- statement:
--   The Auto construction uses the conj e Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L94-L99
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L94-L99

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

theorem Auto.conj_eZ (k : ℤ) (θ : ℝ) : conj (eZ k θ) = eZ (-k) θ := by sorry
