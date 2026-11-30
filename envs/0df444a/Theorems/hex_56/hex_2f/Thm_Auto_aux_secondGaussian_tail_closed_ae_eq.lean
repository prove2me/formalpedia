-- Prove2me | Theorems.hex_56.hex_2f.Thm_Auto_aux_secondGaussian_tail_closed_ae_eq
-- name    : Auto.aux_secondGaussian_tail_closed_ae_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:57.297117+00:00
-- url     : https://prove2.me/theorems/562f305f-d517-4fae-8bc3-7699538365e5
-- title:
--   Auto: aux second Gaussian tail closed ae eq
-- statement:
--   For `Auto.secondGaussianEstimate`, the closed quadratic tail
--    agrees almost everywhere
--   with the open tail whose integral is elementary.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13311-L13333
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13311-L13333

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_secondGaussian_tail_closed_ae_eq :
    (fun x : ℝ => if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) =ᵐ[volume]
      fun x : ℝ => if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0 := by sorry
