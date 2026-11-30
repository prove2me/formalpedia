-- Prove2me | Theorems.hex_d2.hex_fc.Thm_Auto_aux_positivityPrecomposeTuple_apply
-- name    : Auto.aux_positivityPrecomposeTuple_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:36:18.717834+00:00
-- url     : https://prove2.me/theorems/d2fcc147-f2f5-47a0-b8b5-b497bce931dc
-- title:
--   Auto: aux positivity Precompose Tuple apply
-- statement:
--   Auxiliary pointwise formula for the precomposed Schwartz tuple.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9723-L9728
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9723-L9728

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

theorem Auto.aux_positivityPrecomposeTuple_apply (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (a : Fin n) (z : RealVector n) :
    aux_positivityPrecomposeTuple n k hkn i F a z =
      F a ((aux_positivityFullCoordinatePerm n k hkn i).symm z) := by sorry
