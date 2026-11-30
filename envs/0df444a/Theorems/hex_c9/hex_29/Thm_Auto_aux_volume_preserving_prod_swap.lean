-- Prove2me | Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap
-- name    : Auto.aux_volume_preserving_prod_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:35:26.823343+00:00
-- url     : https://prove2.me/theorems/c929b1ba-3f98-5572-8a09-5379ef1e4eda
-- title:
--   Auto: aux volume preserving prod swap
-- statement:
--   Auxiliary product-coordinate permutation.  The measure-parametric statement
--   is the form that composes without any ambiguity between product and Borel
--   measure-space instances in affine changes of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L430-L434
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L430-L434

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

theorem Auto.aux_volume_preserving_prod_swap {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) (ν : Measure F)
    [SFinite μ] [SFinite ν] :
    MeasurePreserving (Prod.swap : E × F → F × E) (μ.prod ν) (ν.prod μ) := by sorry
