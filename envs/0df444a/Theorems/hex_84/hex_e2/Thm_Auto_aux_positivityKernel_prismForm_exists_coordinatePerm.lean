-- Prove2me | Theorems.hex_84.hex_e2.Thm_Auto_aux_positivityKernel_prismForm_exists_coordinatePerm
-- name    : Auto.aux_positivityKernel_prismForm_exists_coordinatePerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:12.004139+00:00
-- url     : https://prove2.me/theorems/84e25961-a0c0-4631-8dde-de09c795cf71
-- title:
--   Auto: aux positivity Kernel prism Form exists coordinate Perm
-- statement:
--   Auxiliary existential prism-form conjugacy for the positivity proposition.  It
--   transports the arbitrary distinguished coordinate to the final one and
--   produces the precomposed Schwartz tuple needed for the final-coordinate
--   square identity.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9785-L9820
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9785-L9820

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

theorem Auto.aux_positivityKernel_prismForm_exists_coordinatePerm
    (n k : ℕ) (_hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (rho : KKernel k) (phi : ℝ → ℝ) (i : Fin (k + 1))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    ∃ Fpre : Fin n → SchwartzMap (RealVector n) ℝ,
      prismBrascampLiebForm n (k + 1) (by omega) hkn
        (positivityKernel k rho phi i) (fun a z => F a z) =
      prismBrascampLiebForm n (k + 1) (by omega) hkn
        (positivityKernel k rho phi (Fin.last k)) (fun a z => Fpre a z) := by sorry
