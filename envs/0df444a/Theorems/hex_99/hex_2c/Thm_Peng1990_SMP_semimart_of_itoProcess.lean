-- Prove2me | Theorems.hex_99.hex_2c.Thm_Peng1990_SMP_semimart_of_itoProcess
-- name    : Peng1990.SMP.semimart_of_itoProcess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:25.695592+00:00
-- url     : https://prove2.me/theorems/992ca14b-e651-5a51-9a02-b1f88000e7f4
-- title:
--   Coordinates of an Itô process are Itô semimartingales
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). If $x$ is an $\mathbb R^\iota$-valued Itô process $x(t)=\xi+\int_0^ta\,ds+\sum_j\int_0^t\gamma_j\,dB^j$ (deterministic $\xi$) whose drift coordinates lie in $L^2_{\mathcal F}$, then each coordinate $x_i$ is an Itô semimartingale with initial value $\xi_i$, drift $a_i$ and diffusion $(\gamma_j)_i$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. bookkeeping for equations (1), (5), (6)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_of_itoProcess {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} (hB : Peng1990.SMP.IsStdBrownian P B) {ι : Type*}
  [Fintype ι] {ξ : ι → ℝ} {a : ℝ≥0 → Ω → ι → ℝ} {γ : Fin d → ℝ≥0 → Ω → ι → ℝ} {x : ℝ≥0 → Ω → ι → ℝ}
  (hx : Peng1990.SMP.IsItoProcess (Peng1990.SMP.brownianFiltration hB) P T B ξ a γ x)
  (ha : ∀ (i : ι), Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T fun (s : ℝ≥0) (ω : Ω) => a s ω i) (i : ι) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => x t ω i) (fun _ => ξ i)
      (fun s ω => a s ω i) (fun j s ω => γ j s ω i) := by sorry
