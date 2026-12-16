-- Prove2me | Theorems.hex_52.hex_75.Thm_Chemotaxis_Paper3_exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants
-- name    : Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:11.5837+00:00
-- url     : https://prove2.me/theorems/52752885-5bf9-5fc4-95d6-7c8dbcbd065b
-- title:
--   Conditional quadratic control of the nonlinear cosine-mode residual on the Neumann unit interval
-- statement:
--   Let $I=[0,1]$ and let $p=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be the model parameters. Here $N$ is a positive integer dimension parameter, $\alpha,\gamma,m,\mu,\nu$ are positive real numbers, $\chi_0$ is the real chemotactic coefficient, and $a,b,\beta$ are nonnegative real numbers. The exponents $\alpha,\gamma,m,\beta$ govern logistic loss, signal production, density dependence of the chemotactic flux, and signal saturation, respectively. The coefficients $a,b$ govern logistic growth and loss, while $\mu,\nu$ govern signal decay and production. Take $m=1$ and a real terminal time $T>0$. Let $u$ and $v$ be the classical density and signal fields on the unit interval. At every time $s\in(0,T)$, require $u(s,x)>0$ and $v(s,x)\geq0$ for every $x\in I$. In the open interval they satisfy $u_s=u_{xx}-\chi_0\partial_x\bigl(u(1+v)^{-\beta}v_x\bigr)+R(u)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote partial derivatives and $R(z)=z(a-bz^\alpha)$ is the logistic reaction at density $z$. Both fields have zero normal derivative at $x=0$ and $x=1$ for every such time. Let the real equilibrium densities $u_*,v_*$ satisfy $u_*>0$, $v_*\geq0$, $R(u_*)=0$, and $\mu v_*=\nu u_*^\gamma$.
--
--   Fix a real time $t\in(0,T)$. Write $w(x)=u(t,x)$ on $I$, extended by zero off $I$ when regarded as a real-line profile, and let $\phi=w-u_*$ be the density perturbation. Assume that the linear signal source $f_1=\nu\gamma u_*^{\gamma-1}\phi$ and the remaining signal source $f_2=\nu(w^\gamma-u_*^\gamma)-f_1$ are integrable on $I$. Require the real Neumann cosine coefficient sequences of $\nu w^\gamma$, $\nu u_*^\gamma$, $f_1$, and $f_2$ to be square summable. Require each of $f_1$ and $f_2$ to have weak $H^2$ regularity with homogeneous Neumann conditions and a continuous representative agreeing with the profile at every point of $I$. The even periodic reflection of each representative must have an absolutely summable Fourier coefficient sequence, and its representative on $I$ must have the same cosine coefficients as the original profile at every mode.
--
--   Let $M,C,K_{\mathrm{log}}$ be real constants with $0\leq M\leq1$, $C>0$, and $K_{\mathrm{log}}>0$. For $j=1,2$, let $V_j$ be the signal profile obtained from $f_j$ by the Neumann inverse of $-\partial_x^2+\mu$. Its gradient is $\partial_x V_j$ and its Laplacian profile is $\mu V_j-f_j$. At every $x\in I$, require the absolute values of $V_1$, its gradient, and its Laplacian profile to be at most $CM$, and those of $V_2$, its gradient, and its Laplacian profile to be at most $CM^2$. For every $z\in[u_*/2,3u_*/2]$, require $|R(z)+a\alpha(z-u_*)|\leq K_{\mathrm{log}}|z-u_*|^2$. For every $x\in I$, require $w(x)\in[u_*/2,3u_*/2]$ and $|\phi(x)|\leq M$. Require $\phi\in L^2(I)$ with $\|\phi\|_{L^2(I)}\leq M$, and require both $\phi$ and $R(w)$ to be interval integrable with respect to Lebesgue measure. Require the logistic Taylor remainder $R(w)+a\alpha\phi$ to be almost everywhere strongly measurable for Lebesgue measure restricted to $I$. For every $x\in(0,1)$, require $|w'(x)|\leq M$. Finally, require the spatial derivative of the chemotactic flux remainder to be interval integrable on $I$. This remainder is the flux $w(1+v(t,\cdot))^{-\beta}\partial_x v(t,\cdot)$ minus its linear part $u_*(1+v_*)^{-\beta}\partial_x V_1$.
--
--   The conclusion is conditional on all of these slice hypotheses. For each nonnegative integer mode $n$, let $\widehat g_n$ denote the Neumann cosine coefficient of a profile $g$, let $\lambda_n$ be the corresponding eigenvalue of $-\partial_x^2$, and let $\sigma_n$ be the full linearized modal growth rate at $(u_*,v_*)$. If $S_n$ is the modal source in the density equation with ordinary diffusion separated out, the exact nonlinear residual is $r_n=S_n-(\lambda_n+\sigma_n)\widehat\phi_n$.
--
--   1. The residual admits square-integrable flux-derivative and logistic remainder profiles $F$ and $G$ with a real multiplier $c$ and nonnegative bound constants $B_F$ and $B_G$. Their $L^2(I)$ sizes are bounded by $B_FML$ and $B_GML$, respectively, where the perturbation size bound and the second size bound $L$ both equal the prescribed $M$. The norm is taken with respect to Lebesgue measure on $I$.
--   2. For the same profiles and bounds, the coefficient identity holds at every mode and the associated quadratic coefficient constant $Q$ is identified by
--   $$
--   \widehat{(-cF)}_n+\widehat G_n=r_n\quad(n=0,1,2,\ldots),\qquad M=L,\qquad Q=2\sqrt{2}\bigl(|c|B_F+B_G\bigr)=2\sqrt{2}\bigl(|\chi_0|K_F+K_{\mathrm{log}}\bigr).
--   $$
--   Here $K_F$ is the prescribed flux-derivative $L^2$ bound constant determined by $p,u_*,v_*,C$.
--
--   The result represents the exact residual after subtraction of the full linearized modal growth by two physical-space $L^2$ contributions. It fixes both size scales to the given slice bound and identifies the quadratic constant for this representation.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFluxExpansionNonlinearSnapshot.lean, lines 39-402, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b9.hex_d5.Def_Chemotaxis_Paper3_IntervalDomainChemotaxisRemainderMode
import Definitions.hex_aa.hex_ca.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionNonlinearSnapshot
import Definitions.hex_3f.hex_38.Def_Chemotaxis_Paper3_IntervalDomainFullNonlinearFluxExpansion
import Definitions.hex_b4.hex_a3.Def_Chemotaxis_Paper3_IntervalDomainLogisticRemainderCoeffs
import Definitions.hex_62.hex_92.Def_Chemotaxis_Paper3_IntervalDomainSignalC2Transfer
import Definitions.hex_7e.hex_72.Def_Chemotaxis_Paper3_IntervalDomainSolutionSignalDecomposition
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants
    {p : CM2Params} {T t uStar vStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hm : p.m = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (C Klog : ℝ) (hC : 0 < C) (hKlog : 0 < Klog)
    (hsignal : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2)
    (hlogQuad : ∀ x ∈ Set.Icc (uStar / 2) (3 * uStar / 2),
      |paper3LogisticReaction p x + p.a * p.α * (x - uStar)| ≤
        Klog * |x - uStar| ^ 2)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2))
    (hphi : MemLp (paper3IntervalPerturbationProfile uStar (u t)) 2
      (intervalMeasure 1))
    (hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M)
    (hphi_l2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u t)) ≤ M)
    (hphiInt : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1)
    (hreact : IntervalIntegrable
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      volume 0 1)
    (hlog_meas : AEStronglyMeasurable
      (paper3IntervalLogisticRemainderProfile p uStar (u t))
      (intervalMeasure 1))
    (hwx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (u t)) x| ≤ M)
    (hfluxDerivInt : IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1) :
    ∃ H : FullNonlinearRemainderFluxExpansionData
        (paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t),
      H.flux.bounds.M = M ∧ H.flux.bounds.L = M ∧
        H.toL2Data.quadraticConstant =
          paper3FluxExpansionFullQuadraticConstant p uStar vStar C Klog := by sorry
