-- Prove2me | Theorems.hex_99.hex_60.Thm_Annulus_sum_volume_dense_le
-- name    : Annulus.sum_volume_dense_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:01.811266+00:00
-- url     : https://prove2.me/theorems/9960c46e-173d-5b3b-bdec-c1f0f2339455
-- title:
--   Annulus: sum volume dense le
-- statement:
--   The dense parts of the removed pairs have total area at most `|U_δ| + I(𝒫)`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L139-L206
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L139-L206

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
open Classical

theorem Annulus.sum_volume_dense_le (P : ι → Plank) {pairs : Finset (ι × ι)} (hp : IsPruning P pairs)
    (δ : ℝ) :
    ∑ p ∈ pairs, volume (denseRegion P δ ∩ ((P p.1).carrier ∪ (P p.2).carrier) ∩
        closedBall 0 (5 * kRho)) ≤ volume (denseRegion P δ) + excessF P := by sorry
