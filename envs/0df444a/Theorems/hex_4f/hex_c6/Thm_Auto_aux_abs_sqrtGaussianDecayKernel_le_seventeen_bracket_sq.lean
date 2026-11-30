-- Prove2me | Theorems.hex_4f.hex_c6.Thm_Auto_aux_abs_sqrtGaussianDecayKernel_le_seventeen_bracket_sq
-- name    : Auto.aux_abs_sqrtGaussianDecayKernel_le_seventeen_bracket_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:52:00.803262+00:00
-- url     : https://prove2.me/theorems/4fc609b8-e2e1-463c-bc79-f1ec6403fbbb
-- title:
--   Auto: aux abs sqrt Gaussian Decay Kernel le seventeen bracket sq
-- statement:
--   Auxiliary for Proposition `Auto.sqrtGaussianDecay`, formalized by
--   `sqrtGaussianDecay`: this combines the sharpened $15$ and $3/2$ estimates into the pass-8
--   decay constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L5327-L5348
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L5327-L5348

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real RealInnerProductSpace Topology
noncomputable section

theorem Auto.aux_abs_sqrtGaussianDecayKernel_le_seventeen_bracket_sq (x : ℝ) :
    |aux_sqrtGaussianDecayKernel x| ≤ 17 * bracketBump x ^ 2 := by sorry
