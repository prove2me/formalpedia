-- Prove2me | Theorems.hex_ca.hex_de.Thm_Chemotaxis_Paper3_intervalDomainMassX2SigmaPerturbation_and_norm_le_of_L2_restart_generalM
-- name    : Chemotaxis.Paper3.intervalDomainMassX2SigmaPerturbation_and_norm_le_of_L2_restart_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:19.883748+00:00
-- url     : https://prove2.me/theorems/cade1072-eb45-5986-99b1-5866f0c5359a
-- title:
--   Conditional fractional Neumann smoothing from a positive restart time for general chemotactic mobility
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration, defined for real times on the closed unit interval $[0,1]$. Assume they form a classical solution up to a positive time horizon $T$, with the derivatives in the equations defined pointwise. For every $0<s<T$, assume $u(s,x)>0$ and $v(s,x)\ge 0$ for every $x\in[0,1]$. In the interior $0<x<1$ the equations are
--
--   $$
--   \partial_s u=\partial_{xx}u-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}\partial_xv\bigr),\qquad 0=\partial_{xx}v-\mu v+\nu u^\gamma.
--   $$
--
--   Here $s$ denotes time and $x$ denotes position. Both $u$ and $v$ have zero outward normal derivative at $x=0$ and $x=1$ for every $0<s<T$. The model parameters include a positive integer dimension parameter $N$, while the spatial domain here is the unit interval. The chemotactic coefficient $\chi_0$ is real, $m>0$ is the mobility exponent, $\beta\ge 0$ is the sensitivity exponent, $\mu>0$ is the chemical decay rate, $\nu>0$ is the chemical production coefficient, and $\gamma>0$ is the production exponent. The reaction term $u(a_0-b_0u^\alpha)$ has exponent $\alpha>0$ and nonnegative coefficients $a_0$ and $b_0$, both set to zero in this result.
--
--   Fix real times $0<a<t<T$, with $a$ the restart time and $t$ the evaluation time, and a fractional exponent $0<\sigma<1$. Let $(u_*,v_*)$ be a spatially constant equilibrium with $u_*>0$, $v_*\ge 0$, and $\mu v_*=\nu u_*^\gamma$. The reaction balance is automatic because both reaction coefficients vanish. Assume that $\int_0^1u(s,x)\,dx=u_*$ for every $s>0$. Assume also that the linearization at $(u_*,v_*)$ on the fixed-mass subspace has a spectral gap $g>0$, meaning that the linear growth rate $g_n$ of every nonconstant Neumann cosine mode $n\ge 1$ is at most $-g$.
--
--   For each nonnegative integer $n$, let $\lambda_n=(n\pi)^2$ be the corresponding eigenvalue of the negative Neumann Laplacian and let $c_n(s)$ be the cosine coefficient of $u(s,\cdot)-u_*$. Write $c(s)=(c_n(s))_{n\ge 0}$. Let $F_n(s)$ be the cosine coefficient of the chemotactic divergence term including its factor $-\chi_0$. The full nonlinear modal remainder $R_n(s)$ is $F_n(s)-(\lambda_n+g_n)c_n(s)$, where $g_n$ is the full linearized growth rate in mode $n$. For any square-summable sequence $z=(z_n)_{n\ge 0}$, let $\|z\|_{\ell^2}=(\sum_{n\ge 0}|z_n|^2)^{1/2}$. Assume $\sum_{n\ge 0}|c_n(a)|^2<\infty$. Assume that a real constant $B\ge 0$ is given such that for every $s\in(a,t)$ the sequence $R(s)=(R_n(s))_{n\ge 0}$ is square-summable and $\|R(s)\|_{\ell^2}\le B$.
--
--   Let $X_2^\sigma$ be the spectral domain of $(I-\Delta_N)^\sigma$, where $I$ is the identity and $\Delta_N$ is the Neumann Laplacian on the unit interval. For a spatial function $f$ with cosine coefficients $\widehat f_n$, the squared spectral norm is $\sum_{n\ge 0}(1+\lambda_n)^{2\sigma}|\widehat f_n|^2$, and membership means that this sum is finite. Define the smoothing constant $C$ by
--
--   $$
--   A=1+\left|\frac{\chi_0\nu\gamma u_*^{m+\gamma-1}}{(1+v_*)^\beta}\right|,\qquad C=\left(\frac{\sigma}{e\,g/[2(g+A)]}\right)^\sigma,
--   $$
--
--   where $A$ is an auxiliary constant and $e$ is the base of the natural exponential. Under the stated assumptions, the conditional conclusions are the following.
--
--   1. The perturbation $u(t,\cdot)-u_*$ belongs to $X_2^\sigma$.
--
--   2. Its spectral norm satisfies
--
--   $$
--   \|u(t,\cdot)-u_*\|_{X_2^\sigma}\le C(t-a)^{-\sigma}\exp\bigl(-g(t-a)/2\bigr)\|c(a)\|_{\ell^2}+BC\left(\frac{2}{g}+(g/2)^{\sigma-1}\Gamma(1-\sigma)\right),
--   $$
--
--   where $\Gamma$ is the gamma function and $t-a$ is the elapsed time after the restart.
--
--   The estimate converts square-summability at the restart into fractional Neumann regularity at the later time. The first term bounds the contribution of the restart data, and the second bounds the contribution of the nonlinear remainder by a constant independent of the length of the restart window.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalStrongDuhamelGeneralM.lean, lines 574-764, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator

theorem Chemotaxis.Paper3.intervalDomainMassX2SigmaPerturbation_and_norm_le_of_L2_restart_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (ha : 0 < a) (hat : a < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hma0 : Summable fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff uStar (u a) n‖ ^ 2)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnorm : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B) :
    IntervalDomainX2SigmaPerturbation sigma uStar (u t) ∧
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma * (t - a) ^ (-sigma) *
          Real.exp (-(gap / 2) * (t - a)) *
            coeffL2Norm
              (intervalDomainPerturbationCosineCoeff uStar (u a)) +
        B * restartedKernelMassPositive
          (unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma) sigma (gap / 2) := by sorry
