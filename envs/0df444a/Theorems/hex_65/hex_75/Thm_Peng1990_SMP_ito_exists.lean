-- Prove2me | Theorems.hex_65.hex_75.Thm_Peng1990_SMP_ito_exists
-- name    : Peng1990.SMP.ito_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:16.231665+00:00
-- url     : https://prove2.me/theorems/6575dccf-517c-54c8-9014-97910cee866b
-- title:
--   Existence of a progressive Itô integral
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. For every $H\in L^2_{\mathcal F}(0,T)$ and every coordinate $j$ there exists a progressively measurable process $J$ which is an Itô integral of $H$ against $B^j$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. existence of the Itô integral (Ikeda-Watanabe, Ch. II)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) (j : Fin d)
  (hH : Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T H) :
    ∃ J, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J ∧
      IsStronglyProgressive (brownianFiltration hB) J := by sorry
