-- Prove2me | Theorems.hex_c9.hex_ec.Thm_Auto_capSector_subset_coneSector
-- name    : Auto.capSector_subset_coneSector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:47:40.949125+00:00
-- url     : https://prove2.me/theorems/c9ec856e-cccd-5ad4-b27c-c8646111efc3
-- title:
--   Auto: cap Sector subset cone Sector
-- statement:
--   Every cap sector sits inside the thickened cone sector of Lemma 3.1 with `a = 1`,
--   `h = w`: the cap thickness `|u| ≤ w²` is stronger than `|u| ≤ r w²` when `r ≥ 1`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L705-L711
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L705-L711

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

theorem Auto.capSector_subset_coneSector {w : ℝ} (I : Set ℝ) :
    capSector w I ⊆ coneSector 1 w I := by sorry
