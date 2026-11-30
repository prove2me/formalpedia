-- Prove2me | Theorems.hex_61.hex_e8.Thm_PretorsionImageClosed_Statement_Subcategory_reject_arrow_comp_eq_zero
-- name    : PretorsionImageClosed.Statement.Subcategory.reject_arrow_comp_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:26:50.269771+00:00
-- url     : https://prove2.me/theorems/61e8bdbf-396d-441b-8afe-43d453dbde32
-- title:
--   Subcategory: reject arrow comp eq zero
-- statement:
--   The Subcategory construction uses the reject arrow comp eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Subcategories/Trace.lean#L288-L291
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Subcategories/Trace.lean#L288-L291

module
public import Definitions.hex_f1.hex_61.Def_PretorsionImageClosed_Subcategories_Basic
public import Definitions.hex_18.hex_71.Def_PretorsionImageClosed_Length_Basic
public import Definitions.hex_bd.hex_b3.Def_PretorsionImageClosed_Subobjects_Preimage
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Definitions.hex_0a.hex_77.Def_PretorsionImageClosed_Subcategories_Trace
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Statement ZeroObject
variable {C : Type*} [Category C] [Abelian C]
open PretorsionImageClosed.Statement PretorsionImageClosed.Statement.Subcategory
variable (T : Subcategory C) (X : C)
variable (F : Subcategory C)
variable [HasLength C]
variable {T X}
variable (X)
variable {F X}

theorem PretorsionImageClosed.Statement.Subcategory.reject_arrow_comp_eq_zero (hF : F.IsSubobjectClosed) {Y : C} (g : X ⟶ Y) (hY : F.prop Y) :
    (F.reject X).arrow ≫ g = 0 := by sorry
