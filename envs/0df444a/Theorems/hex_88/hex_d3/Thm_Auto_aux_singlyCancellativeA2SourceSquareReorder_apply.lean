-- Prove2me | Theorems.hex_88.hex_d3.Thm_Auto_aux_singlyCancellativeA2SourceSquareReorder_apply
-- name    : Auto.aux_singlyCancellativeA2SourceSquareReorder_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:25.311642+00:00
-- url     : https://prove2.me/theorems/88d38ddd-36e6-4273-b02f-9674975f2e4e
-- title:
--   Auto: aux singly Cancellative A2 Source Square Reorder apply
-- statement:
--   Auxiliary literal formula for the six-block A-side rearrangement, used by
--   `aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5818-L5823
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5818-L5823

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

theorem Auto.aux_singlyCancellativeA2SourceSquareReorder_apply (k d : ℕ)
    (y0 y1 : RealVector k) (r0 r1 t : ℝ) (x : RealVector (d + 1)) :
    aux_singlyCancellativeA2SourceSquareReorder k d ((((y0, r0), (y1, r1)), x), t) =
      (((y0, y1), (t, aux_oldPrismTail k d x)), (r0, r1)) := by sorry
