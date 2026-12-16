-- Prove2me | Theorems.hex_b2.hex_76.Thm_Chemotaxis_Paper1_weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto_sequence
-- name    : Chemotaxis.Paper1.weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto_sequence
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:37:24.339827+00:00
-- url     : https://prove2.me/theorems/b276e7d1-df1e-5778-9c9d-e4a9af178c6a
-- title:
--   Conditional sequential limit for the full generator of a moving weighted heat Duhamel state
-- statement:
--   Let $\eta,c\in\mathbb R$ be the exponential weight parameter and frame speed. Set $b=c-2\eta$ and $\lambda=\eta^2-c\eta$. On the real space $L^2(\mathbb R)$ with Lebesgue measure, let $S_u$ be the moving weighted heat operator for positive lag $u$, given by the integral kernel $e^{\lambda u}g_u(x+bu-y)$, where $x,y$ are spatial variables and $g_u(w)=(4\pi u)^{-1/2}\exp(-w^2/(4u))$ is the Gaussian at displacement $w$. Let $S_0=I$, the identity, and let $S_u=0$ for $u<0$. Let $B_u=(\partial_x^2+b\partial_x+\lambda)S_u$ for $u>0$ and $B_u=0$ for $u\le0$, where $\partial_x$ denotes spatial differentiation.
--
--   This conditional result assumes real times $a<t$, a Hölder exponent $\theta>0$, nonnegative real constants $H,K$, an initial state $Z_0\in L^2(\mathbb R)$ at time $a$, and an $L^2(\mathbb R)$-valued forcing $F$ defined for real times. For every $s\in[a,t]$ assume $\|F(s)\|_2\le K$ and, for every $s\in[a,t]$ and every $q\in[a,t]$, assume $\|F(s)-F(q)\|_2\le H|s-q|^\theta$. Here $\|\cdot\|_2$ is the $L^2$ norm and $|\cdot|$ denotes absolute value. Assume $q\mapsto S_{t-q}F(q)$ is Bochner integrable over $[a,t]$ and $r\mapsto B_rF(t-r)$ is almost everywhere strongly measurable for Lebesgue measure restricted to $(0,t-a]$, with $r$ denoting a lag. Let $(\varepsilon_n)_{n\in\mathbb N}$ be a real sequence with $0<\varepsilon_n\le t-a$ for every $n$ and $\varepsilon_n\to0$. For each $n$, assume $r\mapsto B_rF(t+\varepsilon_n-r)$ is almost everywhere strongly measurable for Lebesgue measure restricted to $[\varepsilon_n,t-a+\varepsilon_n]$. For the state $Z(t)=S_{t-a}Z_0+\int_a^t S_{t-q}F(q)\,dq$, one has
--
--   $$
--   B_{\varepsilon_n}Z(t)\xrightarrow[n\to\infty]{L^2} B_{t-a}Z_0+\int_0^{t-a}B_r\bigl(F(t-r)-F(t)\bigr)\,dr+(S_{t-a}-I)F(t).
--   $$
--
--   The formula identifies the norm limit along each sequence satisfying the stated conditions. It separates the evolved initial state from the history with the terminal forcing subtracted and the contribution of the constant terminal forcing.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGeneratorShiftConvergence.lean, lines 43-357, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_7b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorRestartNatural
import Definitions.hex_00.hex_8e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorShiftConvergence
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open scoped Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto_sequence
    {eta c a t theta H K : ℝ}
    (hat : a < t) (htheta : 0 < theta)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hhist : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hbase_meas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      (volume.restrict (Set.Ioc (0 : ℝ) (t - a))))
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (hepsh : ∀ n, eps n ≤ t - a)
    (heps : Tendsto eps atTop (nhds 0))
    (hshift_meas : ∀ n, AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t + eps n - r)))
      (volume.restrict (Set.Icc (eps n) (t - a + eps n)))) :
    Tendsto
      (fun n => weightedMovingHeatL2Generator eta c (eps n)
        (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t))
      atTop
      (nhds (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F)) := by sorry
