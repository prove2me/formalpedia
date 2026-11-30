-- Prove2me | Theorems.hex_d3.hex_5a.Thm_Auto_chi_nonneg
-- name    : Auto.chi_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:38:13.987132+00:00
-- url     : https://prove2.me/theorems/d35a86c1-3746-5f42-8147-3d68e08b0501
-- title:
--   Auto: chi nonneg
-- statement:
--   The Auto construction uses the chi nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L779-L779
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L779-L779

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

theorem Auto.chi_nonneg (x : ℝ) : 0 ≤ chi x := by sorry
