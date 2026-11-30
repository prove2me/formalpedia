-- Prove2me | Theorems.hex_8a.hex_ab.Thm_Auto_Kker_eq_tsum_psiPer
-- name    : Auto.Kker_eq_tsum_psiPer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:02.884842+00:00
-- url     : https://prove2.me/theorems/8aab38c0-284a-467f-ad86-aa918e493bb4
-- title:
--   Auto: Kker eq tsum psi Per
-- statement:
--   **Poisson summation**: the kernel is the periodization of `psiPer`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L923-L935
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L923-L935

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

theorem Auto.Kker_eq_tsum_psiPer (s : ℕ) (θ : ℝ) :
    Kker s θ = ∑' n : ℤ, psiPer s (θ + n) := by sorry
