-- Prove2me | Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand
-- name    : Peng1990.SMP.ito_congr_integrand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:13.481054+00:00
-- url     : https://prove2.me/theorems/b73b9ba3-b83b-5ab7-b694-41f465c296c1
-- title:
--   The Itô integral depends on the integrand only up to $dt\otimes dP$-null sets
-- statement:
--   Let $(\mathcal F^t)$ be a filtration, $P$ s-finite and $W$ a process. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. If $J$ is an Itô integral of $H$ against $W$, $H'\in L^2_{\mathcal F}(0,T)$, and $H=H'$ almost everywhere on $[0,T]\times\Omega$ with respect to $dt\otimes dP$, then $J$ is an Itô integral of $H'$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. construction of the Itô integral

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_congr_integrand {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {T : ℝ≥0} {W H H' J : ℝ≥0 → Ω → ℝ} [SFinite P] (hJ : Peng1990.SMP.IsItoIntegral 𝓕 P T W H J)
  (hH' : Peng1990.SMP.L2F 𝓕 P T H')
  (h : ∀ᵐ (q : ℝ × Ω) ∂((volume : Measure ℝ).restrict (Set.Icc 0 ↑T)).prod P, H q.1.toNNReal q.2 = H' q.1.toNNReal q.2) :
    IsItoIntegral 𝓕 P T W H' J := by sorry
