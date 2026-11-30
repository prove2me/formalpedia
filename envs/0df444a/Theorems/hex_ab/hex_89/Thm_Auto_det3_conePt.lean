-- Prove2me | Theorems.hex_ab.hex_89.Thm_Auto_det3_conePt
-- name    : Auto.det3_conePt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:20:24.056132+00:00
-- url     : https://prove2.me/theorems/ab89fd9a-bf7a-5ee6-b1d5-5ef7614b2f88
-- title:
--   Auto: det3 cone Pt
-- statement:
--   The radial parameters factor out of the determinant, which is (3.3).
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L77-L82
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L77-L82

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

theorem Auto.det3_conePt (r₁ r₂ r₃ t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ) :
    det3 (conePt r₁ t₁ ε₁) (conePt r₂ t₂ ε₂) (conePt r₃ t₃ ε₃)
      = r₁ * r₂ * r₃ * D3 t₁ t₂ t₃ ε₁ ε₂ ε₃ := by sorry
