-- Prove2me | Theorems.hex_83.hex_f3.Thm_Auto_aux_positivityKernel_last_nonnegative
-- name    : Auto.aux_positivityKernel_last_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:12.71152+00:00
-- url     : https://prove2.me/theorems/83f3ca64-141c-4d0f-b91f-f97f59e1a338
-- title:
--   Auto: aux positivity Kernel last nonnegative
-- statement:
--   Auxiliary nonnegativity of the final-coordinate positivity kernel.  It is the
--   weighted square identity furnished by the singly-cancellative lift theorem.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9849-L9865
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9849-L9865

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

theorem Auto.aux_positivityKernel_last_nonnegative
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (hrho_nonneg : ∀ u, 0 ≤ rho u)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismBrascampLiebForm n (k + 1) (by omega) hkn
      (positivityKernel k rho phi (Fin.last k)) (fun j x => F j x) := by sorry
