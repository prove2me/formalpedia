-- Prove2me | Theorems.hex_63.hex_c0.Thm_PretorsionImageClosed_FGModuleCat_range_eq_top_of_epi
-- name    : PretorsionImageClosed.FGModuleCat.range_eq_top_of_epi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T01:00:03.516967+00:00
-- url     : https://prove2.me/theorems/63c0f63e-f660-4039-9b83-60f5f1636434
-- title:
--   FGModule Cat: range eq top of epi
-- statement:
--   The FGModule Cat construction uses the range eq top of epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Modules/FiniteModules.lean#L65-L67
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Modules/FiniteModules.lean#L65-L67

module
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Definitions.hex_f5.hex_5d.Def_PretorsionImageClosed_Modules_FiniteModules
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.FGModuleCat
variable {R : Type*} [Ring R] [IsNoetherianRing R]

theorem PretorsionImageClosed.FGModuleCat.range_eq_top_of_epi {X Y : FGModuleCat R} (f : X ⟶ Y) [Epi f] :
    LinearMap.range f.hom.hom = ⊤ := by sorry
