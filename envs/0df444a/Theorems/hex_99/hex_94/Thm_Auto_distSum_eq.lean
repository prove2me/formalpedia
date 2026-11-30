-- Prove2me | Theorems.hex_99.hex_94.Thm_Auto_distSum_eq
-- name    : Auto.distSum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:20:24.982204+00:00
-- url     : https://prove2.me/theorems/99945e99-820f-5097-957d-f284a3502a1c
-- title:
--   Auto: dist Sum eq
-- statement:
--   **The counting identity behind (2.6).**
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L784-L789
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L784-L789

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem Auto.distSum_eq {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    distSum f x = (∑ i, rowSum f i x) ^ 2 - 4 * ∑ i, rowSum f i x ^ 2
      + 2 * ∑ i, ∑ j, symForm f i j x ^ 2 := by sorry
