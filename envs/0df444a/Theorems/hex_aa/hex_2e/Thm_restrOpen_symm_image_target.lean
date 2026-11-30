-- Prove2me | Theorems.hex_aa.hex_2e.Thm_restrOpen_symm_image_target
-- name    : restrOpen_symm_image_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:17.143421+00:00
-- url     : https://prove2.me/theorems/aa2eb11a-a79e-5330-8458-d934b53c6c36
-- title:
--   restr Open symm image target: restr Open symm image target
-- statement:
--   For `t ⊆ φ.target`, the target of `φ` restricted to `φ.symm '' t` is exactly `t`;
--   this computes `(φ.restrOpen (φ.symm '' t) _).target`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L29-L43
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/PartialHomeomorphHelpers.lean#L29-L43

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
set_option autoImplicit true

theorem restrOpen_symm_image_target {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (φ : OpenPartialHomeomorph X Y) {t : Set Y} (ht : t ⊆ φ.target) :
  φ.target ∩ ↑φ.symm ⁻¹' (↑φ.symm '' t) = t := by sorry
