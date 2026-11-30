-- Prove2me | Theorems.hex_d3.hex_a0.Thm_Auto_aux_cauchySchwarzLift_eq_sum_tensorSquareExtension
-- name    : Auto.aux_cauchySchwarzLift_eq_sum_tensorSquareExtension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:00:19.905596+00:00
-- url     : https://prove2.me/theorems/d3a0ff9d-1b45-50f9-8592-c7e84b111272
-- title:
--   Auto: aux cauchy Schwarz Lift eq sum tensor Square Extension
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It rewrites the M-level Cauchy--Schwarz lift as a
--   sum of tensor-square extensions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2659-L2672
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2659-L2672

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

theorem Auto.aux_cauchySchwarzLift_eq_sum_tensorSquareExtension
    (k J : ℕ) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ) :
    cauchySchwarzLift rho phi = fun y => ∑ j,
      tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (fun x => |rho j x|) (phi j) y := by sorry
