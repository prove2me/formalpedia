-- Prove2me | Theorems.hex_a4.hex_14.Thm_Chemotaxis_Paper1_weightedGeneratorForcing_data_of_population_H1
-- name    : Chemotaxis.Paper1.weightedGeneratorForcing_data_of_population_H1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:45:50.7329+00:00
-- url     : https://prove2.me/theorems/a4141375-a6a0-5f49-afac-7f227371f7c8
-- title:
--   Conditional weighted square estimate for the moving-frame generator forcing
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ with real mobility, logistic reaction, and signal production exponents $m,\alpha,\gamma\ge1$, respectively, and real chemotactic coefficient $\chi\ne0$. Assume that the speed $c>0$ strictly exceeds the corrected required speed at the actual coefficient $\chi$ of $p$ and that the real weight rate satisfies $0<\eta<(1+|\chi|^{1/6})^{-1}$. Let $T>0$ be the time horizon and let $u(s,x),v(s,x)$ be a classical population and signal solution for every time $0<s<T$ and position $x\in\mathbb R$. The population is differentiable in time and in space and the signal is differentiable in space there. They satisfy $u_s=u_{xx}-\chi(u^m v_x)_x+f(u)$ and $v_{xx}-v+u^\gamma=0$, where subscripts denote partial derivatives and $f(z)=z(1-z^\alpha)$ is the logistic reaction at the nonnegative population value $z$.
--
--   Let $U,V$ be whole-line population and signal profiles satisfying $U''+cU'-\chi(U^mV')'+f(U)=0$ and $V''-V+U^\gamma=0$, where primes denote spatial derivatives. The pair tends to $(1,1)$ at $-\infty$ and to $(0,0)$ at $+\infty$. Define the wave population ceiling $M_\chi$ to be $1$ for $\chi\le0$ and $(1/(1-\chi))^{1/\alpha}$ for $\chi>0$. For every $x\in\mathbb R$ suppose that $0<U(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$, where $\kappa(c)$ is the prescribed wave decay exponent. Assume that $U$ is continuous and differentiable and that $U'$ is continuous and differentiable with limit zero at both spatial infinities. Assume also that $V$ and $V'$ are differentiable and that $V(x)\ge0$ and $|V(x)|,|V'(x)|\le M_\chi^\gamma$ for every $x\in\mathbb R$.
--
--   Fix $0<t<T$. Write $a(x)=u(t,x+ct)$ and $b(x)=v(t,x+ct)$ for the population and signal at that time in the moving frame. Assume that $a,b,U,V$ have continuous spatial derivatives through order two. Let $M\ge M_\chi$ be a real population bound and assume $0\le a(x)\le M$ for every $x\in\mathbb R$. Require $b=(1-\partial_x^2)^{-1}a^\gamma$, where $\partial_x$ denotes spatial differentiation and the whole-line inverse acts by convolution with the kernel $z\mapsto e^{-|z|}/2$ in the spatial displacement $z$.
--
--   Set $W=e^{\eta x}(a-U)$ and $W'=\eta W+e^{\eta x}(a'-U')$. Assume that both squares are Lebesgue integrable on $\mathbb R$ and let $E_0=\int_{\mathbb R}|W|^2\,dx$ and $E_1=\int_{\mathbb R}|W'|^2\,dx$. Define the weighted forcing by
--   $$
--   F(x)=e^{\eta x}\Bigl[-\chi\bigl((a^m b')'(x)-(U^mV')'(x)\bigr)+f(a(x))-f(U(x))\Bigr].
--   $$
--   Assume in addition that $F$ is almost everywhere strongly measurable with respect to Lebesgue measure, meaning it is an almost everywhere limit of measurable simple functions. Let $L$ be the prescribed Lipschitz bound for $f$ on $[0,M]$. Let $A_1,A_2,A_3,A_4$ denote the four prescribed flux estimate coefficients depending on $p,M$ and let $R_0,R_1$ be the prescribed squared-norm factors for the weighted signal difference and its weighted spatial derivative, respectively, depending on $p,M,\eta$. With these coefficients the flux derivative square bound is
--   $$
--   Q=4\Bigl[A_1^2 E_1+\bigl(A_2+(2m+\gamma)M^{m+\gamma-1}+|\eta|A_1\bigr)^2 E_0+A_3^2 R_1 E_0+\bigl(A_4+|\eta|A_3\bigr)^2 R_0 E_0\Bigr].
--   $$
--   Under these assumptions the conditional conclusions are as follows.
--
--   1. The square $|F|^2$ is Lebesgue integrable on $\mathbb R$.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}|F(x)|^2\,dx\le 2\bigl(|\chi|^2 Q+L^2 E_0\bigr).
--   $$
--
--   This estimate controls the full population forcing paired with the exponentially conjugated moving-frame heat generator at the specified time. It combines the chemotactic flux derivative difference with the logistic reaction difference using only the two weighted population energies on the right.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingTrajectory.lean, lines 415-604, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
open Chemotaxis

theorem Chemotaxis.Paper1.weightedGeneratorForcing_data_of_population_H1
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
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hforcing_meas : AEStronglyMeasurable
      (weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t) volume) :
    Integrable (fun x : ℝ =>
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x ^ 2) ∧
      (∫ x : ℝ,
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x ^ 2) ≤
        weightedGeneratorForcingH1SquareBound p M eta
          (∫ x : ℝ,
            Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2)
          (∫ x : ℝ,
            weightedPopulationX eta
              (coMovingPath c u) U t x ^ 2) := by sorry
