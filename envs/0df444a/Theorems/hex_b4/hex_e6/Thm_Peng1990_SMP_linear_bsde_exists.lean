-- Prove2me | Theorems.hex_b4.hex_e6.Thm_Peng1990_SMP_linear_bsde_exists
-- name    : Peng1990.SMP.linear_bsde_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:18:26.304532+00:00
-- url     : https://prove2.me/theorems/b4e64c95-a922-5d1b-b40e-4ad359f44aaf
-- title:
--   Existence for linear backward SDEs
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Let $A(s,\omega)$ and $C^j(s,\omega)$ be progressive $\iota\times\iota$ matrices with entries bounded by $L$, let $f\in L^2_{\mathcal F}(0,T;\mathbb R^\iota)$ and let $\xi$ be $\mathcal F^T$-measurable with $\xi\in L^2$. Then the linear backward SDE
--   $$-dp(t)=\Big(A(t)p(t)+\sum_{j=1}^dC^j(t)K^j(t)+f(t)\Big)dt-\sum_{j=1}^dK^j(t)\,dB^j(t),\qquad p(T)=\xi,$$
--   has a solution $(p,K)$ in the mission's sense: $p,K^j\in L^2_{\mathcal F}(0,T)$ and for each $t\le T$, almost surely, $p(t)=\xi+\int_t^T(Ap+\sum_jC^jK^j+f)\,ds-\sum_j\int_t^TK^j\,dB^j$.
--
--   This is the existence theorem of Pardoux-Peng in the linear case, used for the first and second adjoint equations (19)-(20).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. Pardoux-Peng (1990) existence of BSDE solutions; adjoint equations (19)-(20)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.linear_bsde_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} (hB : Peng1990.SMP.IsStdBrownian P B) {ι : Type*}
  [Fintype ι] (ξ : Ω → ι → ℝ) (hξm : ∀ (i : ι), StronglyMeasurable[Peng1990.SMP.brownianFiltration hB T] fun (ω : Ω) => ξ ω i)
  (hξ : ∀ (i : ι), MemLp (fun (ω : Ω) => ξ ω i) 2 P) (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
  (L : ℝ)
  (hA : ∀ (i i' : ι), IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => A s ω i i')
  (hC :
    ∀ (j : Fin d) (i i' : ι),
      IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => C j s ω i i')
  (hAb : ∀ (s : ℝ≥0) (ω : Ω) (i i' : ι), |A s ω i i'| ≤ L)
  (hCb : ∀ (j : Fin d) (s : ℝ≥0) (ω : Ω) (i i' : ι), |C j s ω i i'| ≤ L) (f : ℝ≥0 → Ω → ι → ℝ)
  (hf : Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T f) :
    ∃ p K, SolvesBSDE (brownianFiltration hB) P T B ξ
      (fun s ω p' K' => A s ω *ᵥ p' + ∑ j, C j s ω *ᵥ K' j + f s ω) p K := by sorry
