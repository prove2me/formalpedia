-- Prove2me | Theorems.hex_59.hex_79.Thm_Chemotaxis_Paper1_waveStaticNaturalData_of_wave
-- name    : Chemotaxis.Paper1.waveStaticNaturalData_of_wave
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:12.04791+00:00
-- url     : https://prove2.me/theorems/5979067d-1433-56e7-8bc5-002ee6ad2552
-- title:
--   Conditional bounds and regularity for a whole-line chemotaxis wave
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$, where the mobility exponent $m$, the logistic exponent $\alpha$, and the signal production exponent $\gamma$ are real and at least $1$. The chemotactic coefficient $\chi$ is real and nonzero. Let $c>0$ strictly exceed the corrected required speed at the actual coefficient $\chi$ of $p$. The population profile $U$ and signal profile $V$ are real-valued functions on $\mathbb R$ satisfying
--   $$
--   U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0.
--   $$
--   Primes denote spatial derivatives. The profiles tend to $(1,1)$ as the spatial coordinate tends to $-\infty$ and to $(0,0)$ as it tends to $+\infty$. Assume that $0<U(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$ for every $x\in\mathbb R$, where $\kappa(c)$ is the prescribed wave decay exponent and $M_\chi$ is the population ceiling, equal to $1$ for $\chi\le0$ and to $(1/(1-\chi))^{1/\alpha}$ for $\chi>0$. Assume also that $U$ is continuous and differentiable, that $U'$ is continuous and differentiable, and that $U'$ tends to zero at both spatial infinities. The functions $V$ and $V'$ are differentiable, with $V(x)\ge0$ and $|V(x)|,|V'(x)|\le M_\chi^\gamma$ at every $x\in\mathbb R$.
--
--   Write $J=U^mV'$ for the wave flux and $S$ for the shifted reaction evaluated along $U$. Write $D(p)$, $E(p,c)$, $K(p)$, $H(p)$, and $B(p)$ for the prescribed bounds on the population slope, population curvature, flux, flux derivative, and shifted reaction, respectively. Under the stated assumptions, the result is conditional and gives the following conclusions.
--
--   1. The bounds $1$, $D(p)$, $E(p,c)$, $K(p)$, $H(p)$, and $B(p)$ are nonnegative. For every $x\in\mathbb R$,
--   $$
--   \left|\frac{U'(x)}{U(x)}\right|\le1,\qquad |U'(x)|\le D(p),\qquad |U''(x)|\le E(p,c),\qquad |J(x)|\le K(p),\qquad |J'(x)|\le H(p),\qquad |S(x)|\le B(p).
--   $$
--   2. The population curvature $U''$ is continuous. The flux $J$ is differentiable at every point and its derivative $J'$ is continuous. The shifted reaction $S$ is continuous.
--   3. For every real $q>0$ and every $x\in\mathbb R$, the map $r\mapsto(\mathcal G_c(r)J)(x)$ is Lebesgue interval integrable from $0$ to $q$. Here $r$ is the elapsed heat evolution time and $\mathcal G_c(r)$ is the spatial gradient operator for the moving-frame heat evolution at speed $c$.
--
--   These bounds and regularity properties supply the stationary wave data for the weighted energy formulation, including the time integrability needed for the heat-gradient term applied to the wave flux.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityWaveStaticNatural.lean, lines 115-313, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a8.hex_72.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.waveStaticNaturalData_of_wave
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    WaveStaticNaturalData p c U V := by sorry
