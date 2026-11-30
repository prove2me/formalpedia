-- Prove2me | Theorems.hex_69.hex_0f.Thm_Auto_aux_deriv_auxiliaryFunctionBDerivative_complex_integrable
-- name    : Auto.aux_deriv_auxiliaryFunctionBDerivative_complex_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:51:03.343584+00:00
-- url     : https://prove2.me/theorems/690fb838-4ba5-5036-9d96-5745165eea4d
-- title:
--   Auto: aux deriv auxiliary Function BDerivative complex integrable
-- statement:
--   This auxiliary integrability statement supplies the derivative hypothesis for the second
--   inverse-Fourier integration-by-parts step.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L4846-L4850
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L4846-L4850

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

theorem Auto.aux_deriv_auxiliaryFunctionBDerivative_complex_integrable :
    Integrable (deriv (fun y : ℝ => (auxiliaryFunctionBDerivative y : ℂ))) := by sorry
