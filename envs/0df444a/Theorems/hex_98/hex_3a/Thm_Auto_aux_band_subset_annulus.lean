-- Prove2me | Theorems.hex_98.hex_3a.Thm_Auto_aux_band_subset_annulus
-- name    : Auto.aux_band_subset_annulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:53.891423+00:00
-- url     : https://prove2.me/theorems/983a0ec6-34b9-45fd-aa2b-68de1676b8db
-- title:
--   Auto: aux band subset annulus
-- statement:
--   The one-dimensional band in `integralFct` lies in its stated annulus.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1479-L1493
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1479-L1493

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_band_subset_annulus (r : ℝ) (hr : 0 ≤ r) :
    Set.Icc (-r) (-(r / 8)) ∪ Set.Icc (r / 8) r ⊆
      {x : ℝ | r / 8 ≤ |x| ∧ |x| ≤ 8 * r} := by sorry
