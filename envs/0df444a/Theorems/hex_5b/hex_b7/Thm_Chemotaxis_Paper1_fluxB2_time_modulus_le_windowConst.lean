-- Prove2me | Theorems.hex_5b.hex_b7.Thm_Chemotaxis_Paper1_fluxB2_time_modulus_le_windowConst
-- name    : Chemotaxis.Paper1.fluxB2_time_modulus_le_windowConst
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:15.277282+00:00
-- url     : https://prove2.me/theorems/5bb76df6-c209-5d5f-a3ef-cbe6ce9eda13
-- title:
--   Conditional time modulus for the logarithmically regularized chemotaxis coefficient
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ consist of the real chemotactic flux exponent $m\ge1$, reaction exponent $\alpha\ge1$, signal production exponent $\gamma\ge1$, and chemotactic sensitivity $\chi$. Let $u(q,x)$ and $v(q,x)$ be real population and signal fields for real time $q$ and position $x\in\mathbb R$, and let $U$ be a real population profile on $\mathbb R$. Take nonnegative real constants $M$, $H$, and $B_{\log}$, real times $s$ and $t$, and a real scale $d\in[0,1]$. For every $q$, assume that $u(q,\cdot)$ is continuous and bounded and that $v(q,\cdot)$ is the whole-line elliptic response to $u(q,\cdot)^\gamma$ with unit diffusion and unit decay. Assume $0\le u(q,x)\le M$ for every $q$ and $x$, and $0<U(x)\le M$ and $|U'(x)/U(x)|\le B_{\log}$ for every $x$. Here a prime and $\partial_x$ denote spatial differentiation. Assume also that $|u(s,x)-u(t,x)|\le H d^{1/2}$ for every $x$.
--
--   Write $\mathcal A_a(q,x)$ for the population sensitivity coefficient of exponent $a$ associated with $u$ and $U$, evaluated at time $q$ and position $x$. Set $b(q,x)=mU'(x)\partial_xv(q,x)\mathcal A_{m-1}(q,x)$. Let $L_\gamma(M)$ be the power-map Lipschitz coefficient on $[0,M]$ for exponent $\gamma$. Let $K_A$ and $K_P$ be the prescribed time-window constants for the population sensitivity and the power sensitivity, respectively, with parameters $p$, $M$, and $H$. Set $\theta=1/2$ when $m=1$ and $\theta=\min\{1,m-1\}/2$ otherwise. Under the stated assumptions, for every $x\in\mathbb R$,
--
--   $$
--   |b(s,x)-b(t,x)|\le m B_{\log}\bigl[L_\gamma(M)H(m+1)M^{m-1}+M^\gamma(K_A+K_P)\bigr]d^\theta.
--   $$
--
--   This conditional estimate transfers the assumed population increment at the two selected times to a pointwise time modulus for the coefficient, with a bound independent of position.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingPowerHolderWindow.lean, lines 399-542, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Definitions.hex_84.hex_d7.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderWindow
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.fluxB2_time_modulus_le_windowConst
    (p : CMParams) {M Hu Blog d s t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hBlog : 0 ≤ Blog)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |fluxB2 p u v U s x - fluxB2 p u v U t x| ≤
        fluxB2TimeWindowConst p M Hu Blog *
          d ^ forcingTimeExponent p := by sorry
