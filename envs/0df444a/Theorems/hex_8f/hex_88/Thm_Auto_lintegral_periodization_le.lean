-- Prove2me | Theorems.hex_8f.hex_88.Thm_Auto_lintegral_periodization_le
-- name    : Auto.lintegral_periodization_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:40:45.126534+00:00
-- url     : https://prove2.me/theorems/8f88271c-6a37-5e90-b72a-a143be9d978e
-- title:
--   Auto: lintegral periodization le
-- statement:
--   **Periodization**: the `L¹([0,1])` mass of a periodization is at most the `L¹(ℝ)` mass
--   of the function. Stated with `lintegral`, so no integrability hypothesis is needed.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L939-L973
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L939-L973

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

theorem Auto.lintegral_periodization_le {G : ℝ → ℂ} (hG : Measurable G) :
    ∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖∑' n : ℤ, G (θ + n)‖ₑ ≤ ∫⁻ y, ‖G y‖ₑ := by sorry
