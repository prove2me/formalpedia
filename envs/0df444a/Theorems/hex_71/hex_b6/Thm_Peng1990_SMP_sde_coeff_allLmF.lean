-- Prove2me | Theorems.hex_71.hex_b6.Thm_Peng1990_SMP_sde_coeff_allLmF
-- name    : Peng1990.SMP.sde_coeff_allLmF
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:12:16.296889+00:00
-- url     : https://prove2.me/theorems/71b62f9e-250c-42be-a920-0338db34fbab
-- title:
--   Coefficients along an SDE solution have all moments
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ its natural (uncompleted) filtration. Call a random field $b:[0,\infty)\times\Omega\times\mathbb R^\iota\to\mathbb R^\iota$ a Lipschitz coefficient with constant $L$ on $[0,T]$ if (1) $(s,\omega)\mapsto b(s,\omega,x)$ is progressive for each $x$, (2) $|b(s,\omega,x)-b(s,\omega,x')|\le L|x-x'|$ for all $s,\omega,x,x'$, and (3) $b(\cdot,\cdot,0)$ is progressive with $E\int_0^T|b(s,0)|^m\,ds<\infty$ for every $m$. A solution of the SDE $dx=b(s,x)\,ds+\sum_jc^j(s,x)\,dB^j$, $x(0)=\xi$, is a progressive process with $\sup_{t\le T}E|x(t)|^2<\infty$ satisfying the integral equation a.s. for each $t\le T$, with Itô integrals in the mission's sense. If $b,c^j$ are Lipschitz coefficients on $[0,T]$ and $x$ solves the SDE, then the processes $s\mapsto b(s,x(s))$ and $s\mapsto c^j(s,x(s))$ are progressive and satisfy $E\int_0^T|\cdot|^m\,ds<\infty$ for every $m$.
--
--   This is the SDE layer used for the state equation, the variational equations and their moment estimates (Lemma 1 of the paper).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. SDE moment estimates

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.sde_coeff_allLmF {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]
  (hB : Peng1990.SMP.IsStdBrownian P B) {ξ : ι → ℝ} {b : ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ}
  {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ} {L : ℝ}
  (hb : Peng1990.SMP.LipCoeff (Peng1990.SMP.brownianFiltration hB) P T b L)
  (hc : ∀ (j : Fin d), Peng1990.SMP.LipCoeff (Peng1990.SMP.brownianFiltration hB) P T (c j) L) {x : ℝ≥0 → Ω → ι → ℝ}
  (hx : Peng1990.SMP.SolvesSDE (Peng1990.SMP.brownianFiltration hB) P T B ξ b c x) :
    AllLmF (brownianFiltration hB) P T (fun s ω => b s ω (x s ω)) ∧
      ∀ j, AllLmF (brownianFiltration hB) P T (fun s ω => c j s ω (x s ω)) := by sorry
