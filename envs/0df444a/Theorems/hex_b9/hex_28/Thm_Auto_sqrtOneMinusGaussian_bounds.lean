-- Prove2me | Theorems.hex_b9.hex_28.Thm_Auto_sqrtOneMinusGaussian_bounds
-- name    : Auto.sqrtOneMinusGaussian_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:57:42.090196+00:00
-- url     : https://prove2.me/theorems/b928cb42-d63d-43b8-a57f-5feb9e00e111
-- title:
--   Auto: sqrt One Minus Gaussian bounds
-- statement:
--   **Proposition.**
--
--   The function
--
--   $$
--           f(x)=\sqrt{1-\mathfrak{g}(x)}
--   $$
--
--   is well-defined
--   using the nonnegative square root and is continuous on $\mathbb{R}$.
--   For $|x|\le \frac 12$, we have
--
--   $$
--           f(x)\ge \tfrac 12 |x|
--   $$
--
--   and for $|x|\ge \frac 12$ we have
--
--   $$
--           1-\mathfrak{g}(x)\le f(x)\le 1.
--   $$
--
--   See also `Auto.sqrtOneMinusGaussian`,
--   `Auto.sqrtOneMinusGaussian_wellDefined`,
--   `Auto.continuous_sqrtOneMinusGaussian`,
--   `Auto.sqrtOneMinusGaussian_lower`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L1766-L1782
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L1766-L1782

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

theorem Auto.sqrtOneMinusGaussian_bounds (x : ℝ) (_hx : 1 / 2 ≤ |x|) :
    1 - gaussian x ≤ sqrtOneMinusGaussian x ∧ sqrtOneMinusGaussian x ≤ 1 := by sorry
