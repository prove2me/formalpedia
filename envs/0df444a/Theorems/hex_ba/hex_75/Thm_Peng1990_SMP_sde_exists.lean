-- Prove2me | Theorems.hex_ba.hex_75.Thm_Peng1990_SMP_sde_exists
-- name    : Peng1990.SMP.sde_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:12:30.601019+00:00
-- url     : https://prove2.me/theorems/ba75c9aa-0d43-4597-afd1-cf3a52d2784e
-- title:
--   Existence for SDEs with Lipschitz coefficients
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ its natural (uncompleted) filtration. Call a random field $b:[0,\infty)\times\Omega\times\mathbb R^\iota\to\mathbb R^\iota$ a Lipschitz coefficient with constant $L$ on $[0,T]$ if (1) $(s,\omega)\mapsto b(s,\omega,x)$ is progressive for each $x$, (2) $|b(s,\omega,x)-b(s,\omega,x')|\le L|x-x'|$ for all $s,\omega,x,x'$, and (3) $b(\cdot,\cdot,0)$ is progressive with $E\int_0^T|b(s,0)|^m\,ds<\infty$ for every $m$. A solution of the SDE $dx=b(s,x)\,ds+\sum_jc^j(s,x)\,dB^j$, $x(0)=\xi$, is a progressive process with $\sup_{t\le T}E|x(t)|^2<\infty$ satisfying the integral equation a.s. for each $t\le T$, with Itô integrals in the mission's sense. If $b$ and $c^1,\dots,c^d$ are Lipschitz coefficients with constant $L$ on $[0,T]$, then for every $\xi\in\mathbb R^\iota$ the SDE has a solution $x$, and $\sup_{t\le T}E|x(t)|^m<\infty$ for every $m$.
--
--   This is the SDE layer used for the state equation, the variational equations and their moment estimates (Lemma 1 of the paper).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. SDE theory (Ikeda-Watanabe, Ch. IV, Thm 3.1)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.sde_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]
  (hB : Peng1990.SMP.IsStdBrownian P B) (ξ : ι → ℝ) {b : ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ}
  {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ} {L : ℝ}
  (hb : Peng1990.SMP.LipCoeff (Peng1990.SMP.brownianFiltration hB) P T b L)
  (hc : ∀ (j : Fin d), Peng1990.SMP.LipCoeff (Peng1990.SMP.brownianFiltration hB) P T (c j) L) :
    ∃ x, SolvesSDE (brownianFiltration hB) P T B ξ b c x ∧ AllMom P T x := by sorry
