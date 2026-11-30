-- Prove2me | Theorems.hex_cd.hex_09.Thm_Auto_aux_positivityKernel_conj_coordinatePerm
-- name    : Auto.aux_positivityKernel_conj_coordinatePerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:05.401879+00:00
-- url     : https://prove2.me/theorems/cd099819-07ef-471f-ae71-78be5c546c60
-- title:
--   Auto: aux positivity Kernel conj coordinate Perm
-- statement:
--   Auxiliary kernel conjugacy for the positivity argument.  It identifies the
--   literal arbitrary-coordinate kernel with the final-coordinate kernel after
--   the coordinate permutation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9654-L9662
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9654-L9662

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

theorem Auto.aux_positivityKernel_conj_coordinatePerm (k : ℕ) (rho : KKernel k)
    (phi : ℝ → ℝ) (i : Fin (k + 1)) (u : RealVector (k + 1) × ℝ) :
    positivityKernel k rho phi i u =
      positivityKernel k rho phi (Fin.last k)
        (aux_positivityCoordinatePerm k i u.1, u.2) := by sorry
