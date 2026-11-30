-- Prove2me | Theorems.hex_80.hex_e8.Thm_PretorsionImageClosed_IndecomposableSkeleton_trace_union
-- name    : PretorsionImageClosed.IndecomposableSkeleton.trace_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:19:14.789296+00:00
-- url     : https://prove2.me/theorems/80e8db05-2de7-480d-af92-7e20f48fa7ed
-- title:
--   Indecomposable Skeleton: trace union
-- statement:
--   Trace converts unions of selected indecomposables to joins of
--   submodules.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L654-L701
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L654-L701

module
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Definitions.hex_9d.hex_37.Def_PretorsionImageClosed_IndecomposableClosures_Presentations
public import Definitions.hex_f5.hex_5d.Def_PretorsionImageClosed_Modules_FiniteModules
public import Definitions.hex_77.hex_8d.Def_PretorsionImageClosed_IndecomposableClosures_ModuleTraces
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set
open CategoryTheory CategoryTheory.Limits
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
universe u v w
variable {R : Type u} [Ring R] [IsNoetherianRing R]
  {ι : Type v} (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance]
  HasFiniteBiproducts.of_hasFiniteCoproducts

theorem PretorsionImageClosed.IndecomposableSkeleton.trace_union (S T : Set ι) (X : FGModuleCat.{w} R) :
    σ.trace (S ∪ T) X = σ.trace S X ⊔ σ.trace T X := by sorry
