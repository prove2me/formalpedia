-- Prove2me | Theorems.hex_5a.hex_e2.Thm_Auto_aux_deriv_fourierPhase
-- name    : Auto.aux_deriv_fourierPhase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:32.419454+00:00
-- url     : https://prove2.me/theorems/5ae26454-3f80-40e6-b7dd-4826c74c962f
-- title:
--   Auto: aux deriv fourier Phase
-- statement:
--   For `Auto.meanValueBumpEstimate`, this is the first derivative
--    of the Fourier phase
--   needed by the public theorem `meanValueBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4822-L4835
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4822-L4835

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

theorem Auto.aux_deriv_fourierPhase (xi y : ℝ) :
    deriv (fun t : ℝ => (Real.fourierChar (t * y)).1) xi =
      (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) *
        (Real.fourierChar (xi * y)).1 := by sorry
