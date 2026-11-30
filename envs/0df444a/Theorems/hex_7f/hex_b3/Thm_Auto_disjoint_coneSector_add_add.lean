-- Prove2me | Theorems.hex_7f.hex_b3.Thm_Auto_disjoint_coneSector_add_add
-- name    : Auto.disjoint_coneSector_add_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:34:55.384649+00:00
-- url     : https://prove2.me/theorems/7fb33048-d4a7-5fad-9aeb-9ef6f5d6d2c5
-- title:
--   Auto: disjoint cone Sector add add
-- statement:
--   **The first forbidden sum**: `Γ₁ + Γ₂` and `Γ₃ + Γ₄` are disjoint.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L548-L572
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L548-L572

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
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
variable {a h : ℝ} {I₁ I₂ I₃ I₄ : Set ℝ}

theorem Auto.disjoint_coneSector_add_add (ha : 0 < a) (hh : 0 < h)
    (h12 : ∀ s ∈ I₁, ∀ t ∈ I₂, 2 * h ≤ t - s)
    (h23 : ∀ s ∈ I₂, ∀ t ∈ I₃, 2 * h ≤ t - s)
    (h34 : ∀ s ∈ I₃, ∀ t ∈ I₄, 2 * h ≤ t - s) :
    Disjoint (coneSector a h I₁ + coneSector a h I₂)
      (coneSector a h I₃ + coneSector a h I₄) := by sorry
