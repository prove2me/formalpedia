-- Prove2me | Theorems.hex_6a.hex_d0.Thm_Auto_aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct
-- name    : Auto.aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:42.952343+00:00
-- url     : https://prove2.me/theorems/6ad01d99-3a3b-53dc-8e03-9b9698bdcde7
-- title:
--   Auto: aux singly Cancellative A2 Coordinates Grouped corner Product
-- statement:
--   The grouped A² coordinate map takes the lifted corner product to the product
--   of the two level-`k` corner factors.  This is the pointwise form of the A²
--   identification in `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5286-L5298
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5286-L5298

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (p : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2TargetCornerProduct k d F
      (aux_singlyCancellativeA2CoordinatesGrouped k d p) =
      aux_singlyCancellativeA2SourceCornerProduct k d hk F p := by sorry
