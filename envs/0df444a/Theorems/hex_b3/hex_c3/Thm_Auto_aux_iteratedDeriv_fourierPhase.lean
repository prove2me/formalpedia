-- Prove2me | Theorems.hex_b3.hex_c3.Thm_Auto_aux_iteratedDeriv_fourierPhase
-- name    : Auto.aux_iteratedDeriv_fourierPhase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:24.534181+00:00
-- url     : https://prove2.me/theorems/b3c32772-f771-4893-8848-205df187fc2b
-- title:
--   Auto: aux iterated Deriv fourier Phase
-- statement:
--   For `Auto.meanValueBumpEstimate`, this iterates the phase
--    derivative appearing in the
--   proof of the public theorem `meanValueBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4842-L4857
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4842-L4857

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

theorem Auto.aux_iteratedDeriv_fourierPhase (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun t : ℝ => (Real.fourierChar (t * y)).1) =
      fun t => (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ n *
        (Real.fourierChar (t * y)).1 := by sorry
