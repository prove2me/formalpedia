-- Prove2me | Theorems.hex_cb.hex_e1.Thm_Chemotaxis_Paper1_waveStaticBoundedData_of_wave
-- name    : Chemotaxis.Paper1.waveStaticBoundedData_of_wave
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:04:04.270017+00:00
-- url     : https://prove2.me/theorems/cbe115c1-4ccd-5279-b652-6e35e746c9c5
-- title:
--   Conditional whole-line bounds for stationary wave data above the corrected speed threshold
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ consist of the real chemotactic flux exponent $m\ge1$, reaction exponent $\alpha\ge1$, signal production exponent $\gamma\ge1$, and chemotactic sensitivity $\chi$. Assume the real wave speed $c>0$ strictly exceeds the corrected required speed for $p$ at its actual sensitivity $\chi$. Let $U$ and $V$ be real population and signal profiles on $\mathbb R$ satisfying
--
--   $$
--   U''+cU'-\chi(U^m V')'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0.
--   $$
--
--   Primes denote spatial derivatives. Require $(U,V)\to(1,1)$ as the spatial coordinate tends to $-\infty$ and $(U,V)\to(0,0)$ as it tends to $+\infty$. Let $M_\chi$ be the prescribed wave amplitude bound for $p$, and write $\kappa(c)=(c-\sqrt{c^2-4})/2$ for the decay rate, with the real square root taken as zero for a negative argument. Assume $0<U(y)\le\min\{M_\chi,e^{-\kappa(c)y}\}$ for every $y\in\mathbb R$. Assume $U$ is continuous and differentiable, $U'$ is continuous and differentiable with limit zero at both spatial ends, and $V$ and $V'$ are differentiable at every point. Assume also that $V(y)\ge0$, $|V(y)|\le M_\chi^\gamma$, and $|V'(y)|\le M_\chi^\gamma$ for every $y$.
--
--   Write $F$ for the whole-line wave flux and $G$ for the shifted reaction evaluated at $U$. Denote the prescribed bounds for $U''$, $F$, $F'$, and $G$ by $E(p,c,D)$, $K_F(p)$, $K_{F'}(p,D)$, and $K_G(p)$, respectively, where $D$ is the first-derivative budget. Under the stated assumptions there exists a real $D\ge0$ for which all of the following hold.
--
--   1. The logarithmic derivative bound $1$ and the four prescribed bounds are nonnegative, and for every $y\in\mathbb R$,
--
--   $$
--   \left|\frac{U'(y)}{U(y)}\right|\le1,\qquad |U'(y)|\le D,\qquad |U''(y)|\le E(p,c,D),\qquad |F(y)|\le K_F(p),\qquad |F'(y)|\le K_{F'}(p,D),\qquad |G(y)|\le K_G(p).
--   $$
--
--   2. The second derivative $U''$ is continuous. The flux $F$ is differentiable at every point with continuous derivative $F'$. The shifted reaction $G$ is continuous.
--
--   3. For every real $q>0$ and every evaluation point $x\in\mathbb R$, the spatial gradient at $x$ of the moving-frame heat evolution of $F$ at speed $c$ is Lebesgue interval integrable as a function of the heat evolution time $r$ from $0$ to $q$.
--
--   This conditional result supplies a single derivative budget together with the whole-line bounds, regularity, and time integrability needed for the exact-weight energy formulation.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityWaveStaticBoundedNatural.lean, lines 99-295, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_3e.hex_76.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticBoundedNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.waveStaticBoundedData_of_wave
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ D : ℝ, WaveStaticBoundedData p c U V D := by sorry
