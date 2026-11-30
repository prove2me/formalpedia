-- Prove2me | Theorems.hex_b1.hex_4d.Thm_Auto_lintegral_enorm_psiPer_lt_top
-- name    : Auto.lintegral_enorm_psiPer_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:46:19.912511+00:00
-- url     : https://prove2.me/theorems/b14d3557-44d4-5323-bec8-63de2de96f22
-- title:
--   Auto: lintegral enorm psi Per lt top
-- statement:
--   The Auto construction uses the lintegral enorm psi Per lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1298-L1299
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1298-L1299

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
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff

theorem Auto.lintegral_enorm_psiPer_lt_top : (∫⁻ y, ‖psiPer 0 y‖ₑ) < ⊤ := by sorry
