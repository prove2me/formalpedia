-- Prove2me | Theorems.hex_7f.hex_f5.Thm_Peng1990_SMP_sde_unique_ae
-- name    : Peng1990.SMP.sde_unique_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:21.978697+00:00
-- url     : https://prove2.me/theorems/7ff509cb-07ca-5b10-a643-f20756f71b67
-- title:
--   Uniqueness for SDEs with Lipschitz coefficients
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ its natural (uncompleted) filtration. Call a random field $b:[0,\infty)\times\Omega\times\mathbb R^\iota\to\mathbb R^\iota$ a Lipschitz coefficient with constant $L$ on $[0,T]$ if (1) $(s,\omega)\mapsto b(s,\omega,x)$ is progressive for each $x$, (2) $|b(s,\omega,x)-b(s,\omega,x')|\le L|x-x'|$ for all $s,\omega,x,x'$, and (3) $b(\cdot,\cdot,0)$ is progressive with $E\int_0^T|b(s,0)|^m\,ds<\infty$ for every $m$. A solution of the SDE $dx=b(s,x)\,ds+\sum_jc^j(s,x)\,dB^j$, $x(0)=\xi$, is a progressive process with $\sup_{t\le T}E|x(t)|^2<\infty$ satisfying the integral equation a.s. for each $t\le T$, with Itô integrals in the mission's sense. If $b,c^j$ are Lipschitz coefficients on $[0,T]$ and $x,x'$ both solve the SDE with the same initial value, then $x(t)=x'(t)$ a.s. for every $t\le T$.
--
--   This is the SDE layer used for the state equation, the variational equations and their moment estimates (Lemma 1 of the paper).
--
--   This restates the retired `Peng1990.SMP.sde_unique` without its unused extra binder `(t : ℝ≥0)` (shadowed by the conclusion's `∀ t ≤ T`), which broke the server's statement check.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. uniqueness (Itô isometry / Gronwall)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.sde_unique_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]
  (hB : Peng1990.SMP.IsStdBrownian P B) {ξ : ι → ℝ} {b : ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ}
  {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ} {L : ℝ}
  (hb : Peng1990.SMP.LipCoeff (Peng1990.SMP.brownianFiltration hB) P T b L)
  (hc : ∀ (j : Fin d), Peng1990.SMP.LipCoeff (Peng1990.SMP.brownianFiltration hB) P T (c j) L) {x x' : ℝ≥0 → Ω → ι → ℝ}
  (hx : Peng1990.SMP.SolvesSDE (Peng1990.SMP.brownianFiltration hB) P T B ξ b c x)
  (hx' : Peng1990.SMP.SolvesSDE (Peng1990.SMP.brownianFiltration hB) P T B ξ b c x') :
    ∀ t ≤ T, x t =ᵐ[P] x' t := by sorry
