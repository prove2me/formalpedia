-- Prove2me | Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
-- name    : Peng1990.SMP.ito_unique_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:21.197412+00:00
-- url     : https://prove2.me/theorems/94be0be4-2b2d-5f05-a659-3fcae2403247
-- title:
--   Uniqueness of the Itô integral
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. If $J$ is an Itô integral of $H$ and $J'$ an Itô integral of $H'$ against the same coordinate $B^j$, and $H=H'$ $dt\otimes dP$-a.e. on $[0,T]\times\Omega$, then $J(t)=J'(t)$ a.s. for every $t\le T$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
--
--   This restates the retired `Peng1990.SMP.ito_unique` without its unused extra binder `(t : ℝ≥0)` (shadowed by the conclusion's `∀ t ≤ T`), which broke the server's statement check.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. uniqueness (Itô isometry / Gronwall)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_unique_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {H H' J J' : ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {j : Fin d}
  (hJ : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j) H J)
  (hJ' : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j) H' J')
  (h : ∀ᵐ (q : ℝ × Ω) ∂((volume : Measure ℝ).restrict (Set.Icc 0 ↑T)).prod P, H q.1.toNNReal q.2 = H' q.1.toNNReal q.2) :
    ∀ t ≤ T, J t =ᵐ[P] J' t := by sorry
