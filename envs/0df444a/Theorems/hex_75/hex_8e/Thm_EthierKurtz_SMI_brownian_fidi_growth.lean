-- Prove2me | Theorems.hex_75.hex_8e.Thm_EthierKurtz_SMI_brownian_fidi_growth
-- name    : EthierKurtz.SMI.brownian_fidi_growth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:40:31.314881+00:00
-- url     : https://prove2.me/theorems/758ea854-be96-48aa-bcad-3d54a22d27a8
-- title:
--   A Brownian motion with everywhere continuous paths and subquadratic growth
-- statement:
--   For every $v\ge0$ there is a probability space $(\Omega',\mathcal F',P')$ carrying a process $(W_t)_{t\ge0}$ such that
--
--   1. each $W_t$ is measurable, every path $t\mapsto W_t(\omega)$ is continuous and $W_0(\omega)=0$;
--   2. for every $\omega$, $W_t(\omega)/(1+t)^2\to0$ as $t\to\infty$;
--   3. for every finite index set $\iota$ and times $(t_i)_{i\in\iota}$, the vector $(W_{t_i})_{i\in\iota}$ is centered Gaussian with covariance
--   $$\operatorname{Cov}(W_{t_i},W_{t_j})=v\min(t_i,t_j).$$
--
--   That is, $W=\sqrt v\,B$ for a standard Brownian motion $B$, modified on a null set so that continuity and growth hold for every sample point. It serves as the limit process in functional central limit theorems.
-- source:
--   Standard; Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 5, Sec. 1 (Brownian motion); law of large numbers for Brownian motion via time inversion

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem brownian_fidi_growth (v : ℝ) (hv : 0 ≤ v) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ t, Measurable (W t)) ∧
      (∀ ω, Continuous (fun t => W t ω)) ∧ (∀ ω, W 0 ω = 0) ∧
      (∀ ω, Tendsto (fun t : ℝ≥0 => W t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0)) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0),
        P'.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j)) := by
  sorry

end EthierKurtz.SMI
