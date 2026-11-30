-- Prove2me | Theorems.hex_63.hex_68.Thm_PretorsionImageClosed_IndecomposableSkeleton_trace_mono
-- name    : PretorsionImageClosed.IndecomposableSkeleton.trace_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:17:16.531471+00:00
-- url     : https://prove2.me/theorems/6368b2d5-b7b7-4a1b-80c3-386a713fc470
-- title:
--   Indecomposable Skeleton: trace mono
-- statement:
--   Trace is monotone in the selected representatives.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L119-L129
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/IndecomposableClosures/ModuleTraces.lean#L119-L129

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

theorem PretorsionImageClosed.IndecomposableSkeleton.trace_mono {S T : Set ι} (hST : S ⊆ T)
    (X : FGModuleCat.{w} R) :
    σ.trace S X ≤ σ.trace T X := by sorry
