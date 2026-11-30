-- Prove2me | Theorems.hex_9f.hex_08.Thm_Peng1990_SMP_semimart_det_mul
-- name    : Peng1990.SMP.semimart_det_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:34.407649+00:00
-- url     : https://prove2.me/theorems/9f08c549-9f45-5c6c-baf7-a2a3ed216f7c
-- title:
--   Product of a semimartingale with a $C^1$ function of time
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Call $X$ a semimartingale with data $(X_0,a,\gamma)$ on $[0,T]$ if $X$ is progressive, $X_0\in L^2$, $a,\gamma^1,\dots,\gamma^d\in L^2_{\mathcal F}(0,T)$, and for every $t\le T$, almost surely,
--   $$X(t)=X_0+\int_0^ta(s)\,ds+\sum_{j=1}^d\int_0^t\gamma^j(s)\,dB^j(s).$$
--   Let $X$ be a semimartingale with data $(X_0,a,\gamma)$ and let $\varphi:\mathbb R\to\mathbb R$ be continuously differentiable. Then $\varphi(t)X(t)$ is a semimartingale with data
--   $$\big(\varphi(0)X_0,\ \ \varphi'X+\varphi a,\ \ \varphi\gamma\big).$$
--   It is used with $\varphi(t)=e^{\beta t}$ in the weighted energy estimates for backward SDEs.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. product rule for a deterministic $C^1$ factor

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_det_mul {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
  {γ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ) (φ φ' : ℝ → ℝ)
  (hφ : ∀ (s : ℝ), HasDerivAt φ (φ' s) s) (hφ' : Continuous φ') :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => φ t * X t ω) (fun ω => φ 0 * X0 ω)
      (fun s ω => φ' s * X s ω + φ s * a s ω) (fun j s ω => φ s * γ j s ω) := by sorry
