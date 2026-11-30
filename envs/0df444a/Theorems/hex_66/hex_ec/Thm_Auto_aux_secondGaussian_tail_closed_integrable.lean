-- Prove2me | Theorems.hex_66.hex_ec.Thm_Auto_aux_secondGaussian_tail_closed_integrable
-- name    : Auto.aux_secondGaussian_tail_closed_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:38.815522+00:00
-- url     : https://prove2.me/theorems/66ece5e2-f97a-469b-8dd3-b27e3a7ccf98
-- title:
--   Auto: aux second Gaussian tail closed integrable
-- statement:
--   For `Auto.secondGaussianEstimate`, the closed quadratic tail
--    is integrable and has
--   integral four.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13411-L13413
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13411-L13413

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

theorem Auto.aux_secondGaussian_tail_closed_integrable :
    Integrable (fun x : ℝ => if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) := by sorry
