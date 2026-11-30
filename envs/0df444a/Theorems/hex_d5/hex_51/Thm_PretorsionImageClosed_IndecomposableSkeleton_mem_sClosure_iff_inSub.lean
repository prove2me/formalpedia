-- Prove2me | Theorems.hex_d5.hex_51.Thm_PretorsionImageClosed_IndecomposableSkeleton_mem_sClosure_iff_inSub
-- name    : PretorsionImageClosed.IndecomposableSkeleton.mem_sClosure_iff_inSub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T00:48:30.771305+00:00
-- url     : https://prove2.me/theorems/d55181dd-aed4-4c9e-8872-1c30e5510743
-- title:
--   Indecomposable Skeleton: mem s Closure iff in Sub
-- statement:
--   Membership in the submodule closure, unfolded to its presentation.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L556-L558
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L556-L558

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

theorem PretorsionImageClosed.IndecomposableSkeleton.mem_sClosure_iff_inSub (S : Set ι) (j : ι) :
    j ∈ σ.sClosure S ↔ σ.InSub S (σ.obj j) := by sorry
