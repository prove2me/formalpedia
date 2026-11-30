-- Prove2me | Theorems.hex_78.hex_fd.Thm_Peng1990_SMP_ito_moment
-- name    : Peng1990.SMP.ito_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:19.107549+00:00
-- url     : https://prove2.me/theorems/78fdde76-e322-5dd2-b131-aea1909de42d
-- title:
--   Fixed-time moment inequality for Itô integrals
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. Let $k\ge1$ and let $H$ be progressive with $E\int_0^T|H|^{2k}ds<\infty$. If $J$ is an Itô integral of $H$ against $B^j$, then for $t\le T$
--   $$\big(E|J(t)|^{2k}\big)^{1/k}\le(2k^2+2)\int_0^t\big(E|H(s)|^{2k}\big)^{1/k}ds .$$
--   This is a Minkowski-form Burkholder-Davis-Gundy inequality at a fixed time.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. moment estimates for stochastic integrals, used in Lemma 1 of the paper

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_moment {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {H J : ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {j : Fin d}
  (hJ : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j) H J)
  (k : ℕ) (hk : 1 ≤ k) (hH : Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T (2 * k) H) {t : ℝ≥0}
  (ht : t ≤ T) :
    (∫ ω, |J t ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
      momC k * ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, |H s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) := by sorry
