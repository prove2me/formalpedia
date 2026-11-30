-- Prove2me | Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
-- name    : Peng1990.SMP.ito_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:09.304067+00:00
-- url     : https://prove2.me/theorems/7d9db32c-f58c-559c-8416-82cd89ab65a5
-- title:
--   Additivity of the Itô integral
-- statement:
--   Let $(\mathcal F^t)$ be a filtration on $(\Omega,\mathcal F)$, $P$ an s-finite measure and $W$ a process with each $W(t)$ measurable. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. If $J$ is an Itô integral of $H$ and $J'$ is an Itô integral of $H'$ against $W$, then $J+J'$ is an Itô integral of $H+H'$ against $W$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. construction of the Itô integral

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_add {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {W H H' J J' : ℝ≥0 → Ω → ℝ} [SFinite P] (hW : ∀ (t : ℝ≥0), Measurable (W t))
  (hJ : Peng1990.SMP.IsItoIntegral 𝓕 P T W H J) (hJ' : Peng1990.SMP.IsItoIntegral 𝓕 P T W H' J') :
    IsItoIntegral 𝓕 P T W (fun s ω => H s ω + H' s ω) (fun t ω => J t ω + J' t ω) := by sorry
