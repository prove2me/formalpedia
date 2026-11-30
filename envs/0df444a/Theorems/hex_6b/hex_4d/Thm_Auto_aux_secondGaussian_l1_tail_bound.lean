-- Prove2me | Theorems.hex_6b.hex_4d.Thm_Auto_aux_secondGaussian_l1_tail_bound
-- name    : Auto.aux_secondGaussian_l1_tail_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:09:43.009163+00:00
-- url     : https://prove2.me/theorems/6b4dc894-f74b-5fec-84b3-0e04598e5ac7
-- title:
--   Auto: aux second Gaussian l1 tail bound
-- statement:
--   For `Auto.secondGaussianEstimate`, a pointwise closed-tail
--    majorant gives the stated
--   real $L^1$ estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13429-L13448
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13429-L13448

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

theorem Auto.aux_secondGaussian_l1_tail_bound {g : ℝ → ℂ} (A : ℝ) (hg : Integrable g)
    (hpoint : ∀ x : ℝ,
      ‖g x‖ ≤ A * (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0)) :
    (∫ x : ℝ, ‖g x‖) ≤ 4 * A := by sorry
