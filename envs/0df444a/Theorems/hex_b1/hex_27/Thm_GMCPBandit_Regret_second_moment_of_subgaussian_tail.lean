-- Prove2me | Theorems.hex_b1.hex_27.Thm_GMCPBandit_Regret_second_moment_of_subgaussian_tail
-- name    : GMCPBandit.Regret.second_moment_of_subgaussian_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:50.283456+00:00
-- url     : https://prove2.me/theorems/b127eff0-7561-5a96-a059-2315f50ecb4e
-- title:
--   Sub-Gaussian tail $\Rightarrow\ \mathbb E[Y^2]\le4V$
-- statement:
--   Let $(\Omega,\mathbb P)$ be a measure space, $Y$ a real measurable function and $V>0$. Suppose $Y$ has a sub-Gaussian tail with variance proxy $V$:
--   $$\mathbb P\big(|Y|\ge\tau\big)\le2\exp\Big(-\frac{\tau^2}{2V}\Big)\qquad\text{for every }\tau\ge0.$$
--   Then
--   $$\mathbb E\big[Y^2\big]\le4V.$$
--
--   In the proof of Theorem 1 the expected regret of the exploitation rounds is controlled through the estimation error of the whole-sample estimator, (EC.45)–(EC.50). Under the margin condition A.2 the expected regret in a round is bounded by the expected square of that error. This lemma converts the exponential tail of the whole-sample score (`whole_sample_score_bound`, with $V=T\sigma^2x_{\max}^2$) into the second-moment bound $\mathbb E[(\sum_{s\in\mathcal W_k(T)}f'X_{s,i})^2]\le4T\sigma^2x_{\max}^2$. This is the source of the $O(1/t)$ per-round regret and hence of the $\log T$ cumulative regret.
--
--   **Formalization Note** The expectation is the lower Lebesgue integral of $\mathrm{ofReal}(Y^2)$, so no integrability is assumed; the probability bound is stated in $\mathbb R_{\ge0}^\infty$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec6–ec8, proof of Theorem 1, (EC.45)–(EC.50) (expected regret of the third group via the tail of the whole-sample error)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Second moment from a sub-Gaussian tail** (the passage from tail bounds of the estimation error to
its expected square, in the step (EC.45)–(EC.50) of the proof of Theorem 1). If a measurable `Y`
satisfies `ℙ(|Y| ≥ τ) ≤ 2 exp(−τ²/(2V))` for every `τ ≥ 0` (with `V > 0`), then `𝔼[Y²] ≤ 4V`. -/
theorem second_moment_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (hY : Measurable Y) (V : ℝ) (hV : 0 < V)
    (htail : ∀ τ : ℝ, 0 ≤ τ →
      P {ω | τ ≤ |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-τ ^ 2 / (2 * V)))) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * V) := by sorry

end GMCPBandit.Regret
