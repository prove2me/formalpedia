-- Prove2me | Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
-- name    : Auto.aux_continuous_coordinateSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:35:36.722129+00:00
-- url     : https://prove2.me/theorems/b0eb45e6-eb8f-508d-b1ed-675d32403e2c
-- title:
--   Auto: aux continuous coordinate Sum
-- statement:
--   Auxiliary continuity of the finite coordinate sum, used in affine Haar shears.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L51-L53
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L51-L53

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

theorem Auto.aux_continuous_coordinateSum (d : ℕ) : Continuous (@coordinateSum d) := by sorry
