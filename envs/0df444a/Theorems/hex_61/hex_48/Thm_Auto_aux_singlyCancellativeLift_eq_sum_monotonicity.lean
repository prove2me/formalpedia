-- Prove2me | Theorems.hex_61.hex_48.Thm_Auto_aux_singlyCancellativeLift_eq_sum_monotonicity
-- name    : Auto.aux_singlyCancellativeLift_eq_sum_monotonicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:35:06.596267+00:00
-- url     : https://prove2.me/theorems/6148f9f1-32ad-56ae-92de-524e4d7068e8
-- title:
--   Auto: aux singly Cancellative Lift eq sum monotonicity
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It writes the K-level Cauchy--Schwarz lift as a
--   finite sum of monotonicity kernels.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2637-L2652
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2637-L2652

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_singlyCancellativeLift_eq_sum_monotonicity
    (k J : ℕ) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ) :
    singlyCancellativeLift k J rho phi = fun u =>
      ∑ j, monotonicityKernel k (fun v => |rho j v|) (phi j) u := by sorry
