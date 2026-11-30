-- Prove2me | Theorems.hex_b1.hex_50.Thm_Auto_D3_eq
-- name    : Auto.D3_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:21:06.09018+00:00
-- url     : https://prove2.me/theorems/b150e0d0-637c-40c3-9d37-9ad4fc21fb1b
-- title:
--   Auto: D3 eq
-- statement:
--   **(3.1)**: the expansion of `D₃` in the gaps `d₁ = t₂ - t₁` and `d₂ = t₃ - t₂`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L85-L91
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L85-L91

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

theorem Auto.D3_eq (t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ) :
    D3 t₁ t₂ t₃ ε₁ ε₂ ε₃
      = (t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁)
        + ε₁ * (t₃ - t₂) - ε₂ * (t₃ - t₁) + ε₃ * (t₂ - t₁) := by sorry
