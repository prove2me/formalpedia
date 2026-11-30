-- Prove2me | Theorems.hex_9b.hex_9a.Thm_Auto_forbidden_pairing_add_add
-- name    : Auto.forbidden_pairing_add_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:47.870232+00:00
-- url     : https://prove2.me/theorems/9b9ad0c2-e399-4be7-bea7-e155cd5b1f5d
-- title:
--   Auto: forbidden pairing add add
-- statement:
--   **First forbidden pairing**: `ξ₁ + ξ₂ = ξ₃ + ξ₄` is impossible.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L131-L137
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L131-L137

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

theorem Auto.forbidden_pairing_add_add {ξ₁ ξ₂ ξ₃ ξ₄ : EuclideanSpace ℝ (Fin 3)}
    (h₁ : 0 < det3 ξ₁ ξ₃ ξ₄) (h₂ : 0 < det3 ξ₂ ξ₃ ξ₄) :
    ξ₁ + ξ₂ ≠ ξ₃ + ξ₄ := by sorry
