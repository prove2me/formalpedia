-- Prove2me | Theorems.hex_a2.hex_44.Thm_Peng1990_SMP_semimart_of_bsde
-- name    : Peng1990.SMP.semimart_of_bsde
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:41.102768+00:00
-- url     : https://prove2.me/theorems/a244d897-5512-5b8a-924c-2daf78cc6fa4
-- title:
--   Coordinates of a BSDE solution are Itô semimartingales
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). If $(p,K)$ solves the backward equation $p(t)=\xi+\int_t^TF(s,p,K)\,ds-\sum_j\int_t^TK_j\,dB^j$ with $\xi\in L^2$ and $F(\cdot,p,K)\in L^2_{\mathcal F}$, then each coordinate $p_i$ is an Itô semimartingale in forward form: initial value $p_i(0)$, drift $-F_i(s,p(s),K(s))$, diffusion $(K_j)_i$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. used with the adjoint equations (19), (20)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_of_bsde {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} (hB : Peng1990.SMP.IsStdBrownian P B) {ι : Type*}
  [Fintype ι] {ξ : Ω → ι → ℝ} {F : ℝ≥0 → Ω → (ι → ℝ) → (Fin d → ι → ℝ) → ι → ℝ} {p : ℝ≥0 → Ω → ι → ℝ}
  {K : Fin d → ℝ≥0 → Ω → ι → ℝ} (h : Peng1990.SMP.SolvesBSDE (Peng1990.SMP.brownianFiltration hB) P T B ξ F p K)
  (hξ : ∀ (i : ι), MemLp (fun (ω : Ω) => ξ ω i) 2 P)
  (hF :
    ∀ (i : ι),
      Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T fun (s : ℝ≥0) (ω : Ω) =>
        F s ω (p s ω) (fun (j : Fin d) => K j s ω) i)
  (i : ι) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => p t ω i) (fun ω => p 0 ω i)
      (fun s ω => - F s ω (p s ω) (fun j => K j s ω) i) (fun j s ω => K j s ω i) := by sorry
