-- Prove2me | Theorems.hex_7b.hex_51.Thm_Peng1990_SMP_mrt_nat
-- name    : Peng1990.SMP.mrt_nat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:18:25.065466+00:00
-- url     : https://prove2.me/theorems/7b51301b-2d89-5d90-a107-3f22c0c91071
-- title:
--   Martingale representation theorem
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Following the mission's definition, $J$ is an Itô integral of $H$ against $B^j$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dB^j-J(t)|^2\to0$ for all $t\le T$. For every $\mathcal F^T$-measurable $\xi\in L^2(P)$ there are integrands $K^1,\dots,K^d$ and Itô integrals $J^j$ of $K^j$ against $B^j$ on $[0,T]$ such that almost surely
--   $$\xi=E\xi+\sum_{j=1}^dJ^j(T).$$
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
--
--   This corrects the retired `Peng1990.SMP.mrt`, whose measurability hypothesis was stated for the ambient $\sigma$-algebra.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. martingale representation theorem (Ikeda-Watanabe, Ch. II, Thm 6.3), used for existence of adjoint BSDE solutions

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.mrt_nat {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} (hB : Peng1990.SMP.IsStdBrownian P B) (ξ : Ω → ℝ) (hξm : StronglyMeasurable[Peng1990.SMP.brownianFiltration hB T] ξ)
  (hξ : MemLp ξ 2 P) :
    ∃ (K J : Fin d → ℝ≥0 → Ω → ℝ),
      (∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) (J j)) ∧
      ξ =ᵐ[P] fun ω => (∫ ω', ξ ω' ∂P) + ∑ j, J j T ω := by sorry
