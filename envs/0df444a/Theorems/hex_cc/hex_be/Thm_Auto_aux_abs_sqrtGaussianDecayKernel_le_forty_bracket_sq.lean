-- Prove2me | Theorems.hex_cc.hex_be.Thm_Auto_aux_abs_sqrtGaussianDecayKernel_le_forty_bracket_sq
-- name    : Auto.aux_abs_sqrtGaussianDecayKernel_le_forty_bracket_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:46:03.276974+00:00
-- url     : https://prove2.me/theorems/ccbe7c8c-bcc9-547e-b423-afde46781f57
-- title:
--   Auto: aux abs sqrt Gaussian Decay Kernel le forty bracket sq
-- statement:
--   This absolute-value form of the $B$ and scaled Abel estimates is used to establish the
--   Wiener-space conclusion in `sqrtGaussianDecay`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L5300-L5320
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L5300-L5320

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

theorem Auto.aux_abs_sqrtGaussianDecayKernel_le_forty_bracket_sq (x : ℝ) :
    |aux_sqrtGaussianDecayKernel x| ≤ 40 * bracketBump x ^ 2 := by sorry
