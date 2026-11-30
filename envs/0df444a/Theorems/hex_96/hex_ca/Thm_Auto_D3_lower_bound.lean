-- Prove2me | Theorems.hex_96.hex_ca.Thm_Auto_D3_lower_bound
-- name    : Auto.D3_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:06.788843+00:00
-- url     : https://prove2.me/theorems/96cab87f-d67c-52e7-8f5f-2a05aa6371ae
-- title:
--   Auto: D3 lower bound
-- statement:
--   **(3.2)-(3.3)**: on angular intervals separated by at least `2h`, and at thickness
--   `h²`, the normalized determinant is bounded below by `2 h² (d₁ + d₂) > 0`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L95-L107
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L95-L107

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

theorem Auto.D3_lower_bound {h t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ} (hh : 0 < h)
    (h12 : 2 * h ≤ t₂ - t₁) (h23 : 2 * h ≤ t₃ - t₂)
    (he₁ : |ε₁| ≤ h ^ 2) (he₂ : |ε₂| ≤ h ^ 2) (he₃ : |ε₃| ≤ h ^ 2) :
    2 * h ^ 2 * (t₃ - t₁) ≤ D3 t₁ t₂ t₃ ε₁ ε₂ ε₃ := by sorry
