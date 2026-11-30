-- Prove2me | Theorems.hex_b2.hex_d5.Thm_Auto_eta_nonneg
-- name    : Auto.eta_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:47:43.079017+00:00
-- url     : https://prove2.me/theorems/b2d5206b-825a-5db6-876d-4aa56664da82
-- title:
--   Auto: eta nonneg
-- statement:
--   The Auto construction uses the eta nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L762-L762
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L762-L762

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace

theorem Auto.eta_nonneg (x : ℝ) : 0 ≤ eta x := by sorry
