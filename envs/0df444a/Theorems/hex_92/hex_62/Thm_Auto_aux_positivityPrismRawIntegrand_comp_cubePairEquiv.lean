-- Prove2me | Theorems.hex_92.hex_62.Thm_Auto_aux_positivityPrismRawIntegrand_comp_cubePairEquiv
-- name    : Auto.aux_positivityPrismRawIntegrand_comp_cubePairEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:00.578907+00:00
-- url     : https://prove2.me/theorems/926205c5-95b6-508c-93ff-3b900f101a3b
-- title:
--   Auto: aux positivity Prism Raw Integrand comp cube Pair Equiv
-- statement:
--   Auxiliary pointwise raw-integrand conjugacy.  It combines the kernel
--   conjugacy with the cube-product reindexing, and is the core equality in the
--   positivity change of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9748-L9777
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9748-L9777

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

theorem Auto.aux_positivityPrismRawIntegrand_comp_cubePairEquiv
    (n k : ℕ) (hkn : k + 1 ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (i : Fin (k + 1)) (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) :
    aux_positivityPrismRawIntegrand n k hkn
      (positivityKernel k rho phi (Fin.last k))
      (fun a z => aux_positivityPrecomposeTuple n k hkn i F a z)
      (aux_positivityCubePairEquiv k i y) x =
    aux_positivityPrismRawIntegrand n k hkn
      (positivityKernel k rho phi i) (fun a z => F a z) y x := by sorry
