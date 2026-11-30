-- Prove2me | Theorems.hex_54.hex_54.Thm_Auto_aux_doublyCancellativeLift_eq_sum_monotonicity
-- name    : Auto.aux_doublyCancellativeLift_eq_sum_monotonicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:07.142077+00:00
-- url     : https://prove2.me/theorems/545451a1-75ef-57bf-93d4-1b8eb867d400
-- title:
--   Auto: aux doubly Cancellative Lift eq sum monotonicity
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3199-L3208
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3199-L3208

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

theorem Auto.aux_doublyCancellativeLift_eq_sum_monotonicity
    (k J : ℕ) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ) :
    doublyCancellativeLift (k + 1) J (by omega) rho phi = fun u =>
      ∑ j, monotonicityKernel k (fun v => |rho j v|) (phi j) u := by sorry
