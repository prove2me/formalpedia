-- Prove2me | Theorems.hex_9b.hex_88.Thm_Auto_aux_descFactorial_le_two_pow
-- name    : Auto.aux_descFactorial_le_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:31.36222+00:00
-- url     : https://prove2.me/theorems/9b88cc71-e451-4c1e-9aff-7955bd9f6647
-- title:
--   Auto: aux desc Factorial le two pow
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this bounds the falling-factorial
--   coefficient in an iterated derivative of the Fourier multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3214-L3220
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3214-L3220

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

theorem Auto.aux_descFactorial_le_two_pow (m q : ℕ) :
    m.descFactorial q ≤ 2 ^ (m + q ^ 2) := by sorry
