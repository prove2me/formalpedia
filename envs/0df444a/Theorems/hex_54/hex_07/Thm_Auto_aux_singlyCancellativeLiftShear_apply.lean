-- Prove2me | Theorems.hex_54.hex_07.Thm_Auto_aux_singlyCancellativeLiftShear_apply
-- name    : Auto.aux_singlyCancellativeLiftShear_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:48.197268+00:00
-- url     : https://prove2.me/theorems/54070b36-829d-5343-be6e-c43ac7a4021c
-- title:
--   Auto: aux singly Cancellative Lift Shear apply
-- statement:
--   The explicit coordinate formula for `aux_singlyCancellativeLiftShear`.
--   This records the identification used when transporting the tensor-product
--   `W₀` membership back to the literal lifted-kernel formula.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4923-L4928
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4923-L4928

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

theorem Auto.aux_singlyCancellativeLiftShear_apply (k : ℕ)
    (u : RealVector (k + 1) × ℝ) (q : ℝ) :
    aux_singlyCancellativeLiftShear k (u, q) =
      (((fun i => u.1 i.castSucc, u.2 - q), u.1 (Fin.last k) + q), q) := by sorry
