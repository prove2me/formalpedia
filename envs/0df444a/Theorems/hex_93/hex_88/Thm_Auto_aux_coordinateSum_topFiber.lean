-- Prove2me | Theorems.hex_93.hex_88.Thm_Auto_aux_coordinateSum_topFiber
-- name    : Auto.aux_coordinateSum_topFiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:41.203912+00:00
-- url     : https://prove2.me/theorems/9388e9a6-2aae-4075-a289-11dab63bc3d3
-- title:
--   Auto: aux coordinate Sum top Fiber
-- statement:
--   The coordinate sum on the singleton top fibre is its unique coordinate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2175-L2180
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2175-L2180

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

theorem Auto.aux_coordinateSum_topFiber (n : ℕ) (x : RealVector (n - n + 1)) :
    coordinateSum x = x (aux_topFiberIndex n) := by sorry
