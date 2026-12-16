-- Prove2me | Theorems.hex_b3.hex_f0.Thm_Chemotaxis_Paper3_exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform_generalM
-- name    : Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:15.484728+00:00
-- url     : https://prove2.me/theorems/b3f0157c-7ecc-55cf-b8f1-281dee9f9bd2
-- title:
--   Conditional uniform quadratic remainder data for general power chemotaxis on the unit interval
-- statement:
--   Let $p=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be the model parameter tuple. The dimension parameter $N$ is a positive integer. The logistic exponent $\alpha$, signal production exponent $\gamma$, and chemotactic density exponent $m$ are positive, as are the signal decay rate $\mu$ and production rate $\nu$. The logistic growth and damping coefficients $a$ and $b$ and the signal sensitivity exponent $\beta$ are nonnegative. The chemotactic coefficient $\chi_0$ is real with no sign restriction.
--
--   Let $T>0$ and let $u$ and $v$ be the cell density and signal concentration of a classical solution on the closed unit interval $[0,1]$ up to time $T$. At every time $s\in(0,T)$ and every point $x\in[0,1]$, assume $u(s,x)>0$ and $v(s,x)\ge0$. In the interior $x\in(0,1)$ the classical equations are
--   $$
--   u_s=u_{xx}-\chi_0\partial_x\!\left(u^m(1+v)^{-\beta}v_x\right)+u(a-bu^\alpha),\qquad 0=v_{xx}-\mu v+\nu u^\gamma.
--   $$
--   Subscripts denote partial derivatives. Both outward normal derivatives vanish at $x=0$ and $x=1$ for every $s\in(0,T)$. Let $u_*>0$ and $v_*\ge0$ be constant equilibrium values satisfying $u_*(a-bu_*^\alpha)=0$ and $\mu v_*=\nu u_*^\gamma$.
--
--   Fix $t\in(0,T)$ and a real fractional order $\sigma$. Let $d$ be the square root of the sum of the fractional Neumann spectral energy terms of the cosine coefficients of $u(t,\cdot)-u_*$. This distance formula does not separately impose spectral summability. Let $C_0$ and $C_1$ be the value and derivative trace constants at order $\sigma$. The result is conditional on the pointwise realization bounds $|u(t,x)-u_*|\le C_0d$ and $|\partial_x(u(t,x)-u_*)|\le C_1d$ for every $x\in[0,1]$, and on the smallness bound
--   $$
--   d\le\min\left\{R_0,\frac{1}{PE}\right\},\qquad E=1+C_0+C_1,\qquad P=\max\{1,L_m\}.
--   $$
--   Here $R_0$ is the local fractional distance radius for positivity and trace control at $u_*$, $E$ is the combined trace factor, and $L_m$ is the power Lipschitz bound on $[u_*/2,3u_*/2]$ controlling both increments of the map $z\mapsto z^m$ and its derivative $mz^{m-1}$, where $z$ denotes the density argument.
--
--   For each nonnegative integer $n$, let $r_n$ be the full nonlinear remainder coefficient obtained by subtracting $(\lambda_n+g_n)w_n$ from the source coefficient in the modal density equation. Here $w_n$ is the cosine coefficient of $u(t,\cdot)-u_*$, $\lambda_n$ is the Neumann eigenvalue of the negative second derivative, and $g_n$ is the full linearized modal growth rate at the equilibrium. Under the stated conditions there exists a single choice of remainder data with the following properties.
--
--   1. There are square integrable profiles $F$ and $G$ on $[0,1]$ for the chemotactic and logistic contributions. For every $n\ge0$ they satisfy
--   $$
--   r_n=\widehat F_n+\widehat G_n,\qquad \|F\|_{L^2(0,1)}\le K_FML,\qquad \|G\|_{L^2(0,1)}\le K_GML.
--   $$
--   The hats denote Neumann cosine coefficients, the norms use Lebesgue measure, $K_F$ and $K_G$ are nonnegative profile bound constants, and $M$ and $L$ are the nonnegative amplitudes entering the flux estimates.
--
--   2. The amplitudes and the associated quadratic coefficient constant $Q=2\sqrt{2}(K_F+K_G)$ have the exact values
--   $$
--   M=PEd,\qquad L=Ed,\qquad Q=2\sqrt{2}\bigl(|\chi_0|K_{\mathrm{flux}}+K_{\mathrm{log}}\bigr).
--   $$
--   Here $K_{\mathrm{flux}}$ is the fixed flux derivative bound in $L^2(0,1)$ for the general exponent $m$. It is determined by $p$, the equilibrium values, and the fixed elliptic signal estimate controlling the values, gradients, and second derivatives of the linear and quadratic signal responses. The constant $K_{\mathrm{log}}$ is the fixed logistic Taylor remainder bound on the same positive density strip.
--
--   The result represents the exact nonlinear residual after subtraction of the full linearized modal term by two square integrable profiles. It fixes the two amplitudes in their product bounds in terms of the fractional spectral distance and identifies a quadratic coefficient constant independent of the chosen solution and time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongSliceNonlinearEstimateGeneralM.lean, lines 40-215, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
import Definitions.hex_3f.hex_38.Def_Chemotaxis_Paper3_IntervalDomainFullNonlinearFluxExpansion
import Definitions.hex_38.hex_61.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimateGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform_generalM
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar) :
    ∃ H : FullNonlinearRemainderFluxExpansionData
        (paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t),
      H.flux.bounds.M =
          paper3FluxExpansionPowerFactor p uStar *
            (intervalDomainX2SigmaC1Envelope sigma *
              intervalDomainX2SigmaDistance sigma uStar (u t)) ∧
        H.flux.bounds.L =
          intervalDomainX2SigmaC1Envelope sigma *
            intervalDomainX2SigmaDistance sigma uStar (u t) ∧
        H.toL2Data.quadraticConstant =
          paper3FluxExpansionFullQuadraticConstantGeneralM p uStar vStar
            (paper3UniformSignalStrongConstant p uStar heq.u_pos)
            (paper3UniformLogisticTaylorConstant p heq) := by sorry
