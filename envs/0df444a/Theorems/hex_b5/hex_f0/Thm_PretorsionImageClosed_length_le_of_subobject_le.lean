-- Prove2me | Theorems.hex_b5.hex_f0.Thm_PretorsionImageClosed_length_le_of_subobject_le
-- name    : PretorsionImageClosed.length_le_of_subobject_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:19:53.385799+00:00
-- url     : https://prove2.me/theorems/b5f048ae-9e70-4e02-9c39-3925fdacd180
-- title:
--   Pretorsion Image Closed: length le of subobject le
-- statement:
--   The Pretorsion Image Closed construction uses the length le of subobject le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Length/Basic.lean#L94-L95
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Length/Basic.lean#L94-L95

module
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Definitions.hex_18.hex_71.Def_PretorsionImageClosed_Length_Basic
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasLength C]
variable {X : C} (S : Subobject X)

theorem PretorsionImageClosed.length_le_of_subobject_le {S T : Subobject X} (h : S ≤ T) : length (S : C) ≤ length (T : C) := by sorry
