-- Prove2me | Theorems.hex_c3.hex_9b.Thm_Auto_det3_conePt_pos
-- name    : Auto.det3_conePt_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:44:46.137062+00:00
-- url     : https://prove2.me/theorems/c39b095b-181f-5444-a757-bf832a5cc121
-- title:
--   Auto: det3 cone Pt pos
-- statement:
--   The determinant of three cone points on separated intervals is positive.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L110-L120
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L110-L120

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

theorem Auto.det3_conePt_pos {h r₁ r₂ r₃ t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ} (hh : 0 < h)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (h12 : 2 * h ≤ t₂ - t₁) (h23 : 2 * h ≤ t₃ - t₂)
    (he₁ : |ε₁| ≤ h ^ 2) (he₂ : |ε₂| ≤ h ^ 2) (he₃ : |ε₃| ≤ h ^ 2) :
    0 < det3 (conePt r₁ t₁ ε₁) (conePt r₂ t₂ ε₂) (conePt r₃ t₃ ε₃) := by sorry
