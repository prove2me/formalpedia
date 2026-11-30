-- Prove2me | Theorems.hex_85.hex_c4.Thm_PretorsionImageClosed_FGModuleCat_mono_iff_injective
-- name    : PretorsionImageClosed.FGModuleCat.mono_iff_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T00:34:11.363294+00:00
-- url     : https://prove2.me/theorems/85c457f1-5352-4599-83aa-9d3459fd16ed
-- title:
--   FGModule Cat: mono iff injective
-- statement:
--   The FGModule Cat construction uses the mono iff injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Modules/FiniteModules.lean#L36-L44
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Modules/FiniteModules.lean#L36-L44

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

theorem PretorsionImageClosed.FGModuleCat.mono_iff_injective {X Y : FGModuleCat R} (f : X ⟶ Y) : Mono f ↔ Function.Injective f.hom.hom := by sorry
