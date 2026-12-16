-- Prove2me | Theorems.hex_48.hex_de.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_multiplier_ibp_identity_eta
-- name    : Chemotaxis.Paper2.IntervalDomainM.elliptic_multiplier_ibp_identity_eta
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:59.020854+00:00
-- url     : https://prove2.me/theorems/48de19d0-e8ad-589b-9c6c-861cf0df2290
-- title:
--   Weighted identity for the elliptic equation with real exponents
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution on the unit interval for $0<t<T$, where $t$ is time and $x\in[0,1]$ is position. Assume $u>0$ and $v\ge 0$ on the closed interval. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints for $0<t<T$. Subscripts and $\partial_x$ denote partial derivatives. The model includes a positive integer parameter $N$ that does not enter these interval equations. The reaction coefficients are $a,b\ge 0$, with $\alpha>0$ the damping exponent. The chemical decay and production coefficients are $\mu,\nu>0$, with $\gamma>0$ the production exponent. The density exponent in the chemotactic flux is $m>0$, the sensitivity exponent is $\beta\ge 0$, and the sensitivity amplitude is the real parameter $\chi_0$.
--
--   Fix any $t$ with $0<t<T$ and set $U(x)=u(t,x)$ and $V(x)=v(t,x)$, with primes denoting spatial derivatives. For arbitrary real exponents $r$ and $\eta$, where $r$ weights the density and $\eta$ determines the weight $(1+V)^{-\eta}$, one has
--   $$
--   \begin{aligned}
--   \eta\int_0^1 U^r|V'|^2(1+V)^{-(\eta+1)}\,dx
--   ={}&r\int_0^1 U^{r-1}U'V'(1+V)^{-\eta}\,dx\\
--   &+\mu\int_0^1 U^rV(1+V)^{-\eta}\,dx\\
--   &-\nu\int_0^1 U^{r+\gamma}(1+V)^{-\eta}\,dx.
--   \end{aligned}
--   $$
--
--   This identity gives the exact balance between the weighted chemical gradient square, the signed mixed gradient term, and the chemical decay and production integrals.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMFiniteDescent.lean, lines 86-288, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ff.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainMFiniteDescent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem Chemotaxis.Paper2.IntervalDomainM.elliptic_multiplier_ibp_identity_eta
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    let U := intervalDomainLift (u t)
    let V := intervalDomainLift (v t)
    let Signed := ∫ x in (0 : ℝ)..1,
      U x ^ (r - 1) * deriv U x * deriv V x * (1 + V x) ^ (-eta)
    eta * descentVGradient r (eta + 1) u v t =
      r * Signed +
        p.μ * (∫ x in (0 : ℝ)..1,
          U x ^ r * V x * (1 + V x) ^ (-eta)) -
        p.ν * (∫ x in (0 : ℝ)..1,
          U x ^ (r + p.γ) * (1 + V x) ^ (-eta)) := by sorry
