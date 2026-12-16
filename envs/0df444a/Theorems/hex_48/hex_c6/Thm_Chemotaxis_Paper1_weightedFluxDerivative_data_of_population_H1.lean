-- Prove2me | Theorems.hex_48.hex_c6.Thm_Chemotaxis_Paper1_weightedFluxDerivative_data_of_population_H1
-- name    : Chemotaxis.Paper1.weightedFluxDerivative_data_of_population_H1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:15:59.432672+00:00
-- url     : https://prove2.me/theorems/48c64305-2b80-550d-a6ff-c37d9d7e175a
-- title:
--   Conditional weighted square estimate for the chemotactic flux derivative
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$, with real exponents $m,\alpha,\gamma\ge1$ for mobility, logistic reaction, and signal production, respectively, and real chemotactic coefficient $\chi\ne0$. Let the speed $c>0$ strictly exceed the corrected required speed at the actual coefficient $\chi$ of $p$. Choose a real exponential weight rate $0<\eta<(1+|\chi|^{1/6})^{-1}$. Let $u(s,x)$ and $v(s,x)$ be the population and signal of a classical solution on the whole line for $0<s<T$, where $T>0$ is the time horizon, $s$ is time, and $x$ is space. The fields satisfy $u_s=u_{xx}-\chi(u^m v_x)_x+u(1-u^\alpha)$ and $v_{xx}-v+u^\gamma=0$ throughout this domain. The population is differentiable in time and in space and the signal is differentiable in space there. Subscripts denote partial derivatives.
--
--   Let $U,V$ be whole-line population and signal profiles satisfying $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$, with $(U,V)$ tending to $(1,1)$ at $-\infty$ and $(0,0)$ at $+\infty$. Primes denote spatial derivatives. Define $M_\chi=1$ for $\chi\le0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ for $\chi>0$. At every $x\in\mathbb R$ assume $0<U(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$, where $\kappa(c)$ is the prescribed wave decay exponent. Assume that $U$ is continuous and differentiable, that $U'$ is continuous and differentiable with limit zero at both spatial infinities, and that $V$ and $V'$ are differentiable. At every $x\in\mathbb R$ assume $V(x)\ge0$ and $|V(x)|,|V'(x)|\le M_\chi^\gamma$.
--
--   Fix $0<t<T$ and set $a(x)=u(t,x+ct)$ and $b(x)=v(t,x+ct)$ in the frame moving at speed $c$. Assume $a,b,U,V\in C^2(\mathbb R)$, meaning all four profiles have continuous derivatives through order two. Let the real population bound $M$ satisfy $M\ge M_\chi$ and suppose $a(x)\in[0,M]$ for every $x$. Assume exactly the whole-line elliptic resolvent relation $b=(1-\partial_x^2)^{-1}a^\gamma$, where $\partial_x$ denotes spatial differentiation and the inverse is convolution with the kernel $z\mapsto e^{-|z|}/2$ in the spatial displacement $z$.
--
--   Set $W=e^{\eta x}(a-U)$ and $W'=\eta W+e^{\eta x}(a'-U')$. Assume both $|W|^2$ and $|W'|^2$ are Lebesgue integrable on $\mathbb R$ and write $E_0=\int_{\mathbb R}|W|^2\,dx$ and $E_1=\int_{\mathbb R}|W'|^2\,dx$. Let $A_1,A_2,A_3,A_4$ denote the four prescribed flux estimate coefficients depending on $p,M$. Let $R_0,R_1$ denote the prescribed squared-norm factors for the weighted signal difference and its weighted spatial derivative, respectively, depending on $p,M,\eta$. The conditional conclusions are as follows.
--
--   1. For $G(x)=e^{\eta x}[(a^m b')'(x)-(U^mV')'(x)]$, the square $|G|^2$ is Lebesgue integrable on $\mathbb R$.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}|G(x)|^2\,dx\le 4\Bigl[A_1^2 E_1+\bigl(A_2+(2m+\gamma)M^{m+\gamma-1}+|\eta|A_1\bigr)^2 E_0+A_3^2 R_1 E_0+\bigl(A_4+|\eta|A_3\bigr)^2 R_0 E_0\Bigr].
--   $$
--
--   The estimate controls the spatial derivative of the flux difference after multiplication by the exponential weight. It does not estimate the derivative of the already weighted flux difference. At the specified time the only perturbation energies on the right are those of the weighted population difference and its first derivative.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFluxDerivative.lean, lines 313-632, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5f.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFluxDerivative
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.weightedFluxDerivative_data_of_population_H1
    (p : CMParams) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (heta : 0 < eta) (hetaCap : eta < stabilityWeightCap p)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2)) :
    Integrable (fun x : ℝ =>
        (Real.exp (eta * x) *
          (deriv
              (fun y => (coMovingPath c u t y) ^ p.m *
                deriv (coMovingPath c v t) y) x -
            deriv (fun y => (U y) ^ p.m * deriv V y) x)) ^ 2) ∧
      (∫ x : ℝ,
        (Real.exp (eta * x) *
          (deriv
              (fun y => (coMovingPath c u t y) ^ p.m *
                deriv (coMovingPath c v t) y) x -
            deriv (fun y => (U y) ^ p.m * deriv V y) x)) ^ 2) ≤
        weightedFluxDerivativeH1SquareBound p M eta
          (∫ x : ℝ,
            Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2)
          (∫ x : ℝ,
            weightedPopulationX eta
              (coMovingPath c u) U t x ^ 2) := by sorry
