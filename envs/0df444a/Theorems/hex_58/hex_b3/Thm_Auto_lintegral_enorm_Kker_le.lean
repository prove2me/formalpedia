-- Prove2me | Theorems.hex_58.hex_b3.Thm_Auto_lintegral_enorm_Kker_le
-- name    : Auto.lintegral_enorm_Kker_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:42:49.908208+00:00
-- url     : https://prove2.me/theorems/58b320ca-edb0-57fb-8a22-1db455f03a63
-- title:
--   Auto: lintegral enorm Kker le
-- statement:
--   **Lemma 4.1**: the kernel has `L¹([0,1])` norm bounded independently of the scale.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1041-L1047
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1041-L1047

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

theorem Auto.lintegral_enorm_Kker_le (s : ℕ) :
    ∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖Kker s θ‖ₑ ≤ ∫⁻ y, ‖psiPer 0 y‖ₑ := by sorry
