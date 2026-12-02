-- Prove2me | Theorems.hex_74.hex_24.Thm_GPhNGIDiffusion_EMError_harris_weighted_tv
-- name    : GPhNGIDiffusion.EMError.harris_weighted_tv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:19:11.078224+00:00
-- url     : https://prove2.me/theorems/74241401-79e7-5a8c-b4d2-6c446d481fb1
-- title:
--   Harris' theorem: weighted TV contraction (Hairer–Mattingly)
-- statement:
--   This is the weighted total-variation form of Harris' ergodic theorem (Hairer–Mattingly).
--
--   Let $Q$ be a Markov kernel on $\mathbb R^d$, i.e. a measurable map $x\mapsto Q(x,\cdot)$ into probability measures, and let $W:\mathbb R^d\to[0,\infty)$ be measurable. Assume:
--
--   1. **Lyapunov condition.** There are $\gamma\in[0,1)$ and $K>0$ with
--   $$\int W(y)\,Q(x,dy)\le \gamma W(x)+K\qquad\text{for all }x.$$
--   2. **Minorization condition.** For some $R>2K/(1-\gamma)$, some $\alpha\in(0,1]$ and some probability measure $\nu$,
--   $$Q(x,A)\ge \alpha\,\nu(A)\qquad\text{for all measurable }A\text{ and all }x\text{ with }W(x)\le R.$$
--
--   Then there are constants $\beta>0$ and $\bar\alpha\in(0,1)$ such that, for all probability measures $\mu_1,\mu_2$ with $\int W\,d\mu_i<\infty$,
--   $$\big\|\mu_1Q-\mu_2Q\big\|_{TV,\beta W}\le \bar\alpha\,\big\|\mu_1-\mu_2\big\|_{TV,\beta W}.$$
--   Here $\mu Q=\int Q(x,\cdot)\,\mu(dx)$, and $\|\mu_1-\mu_2\|_{TV,V}=\sup\{|\int\varphi\,d\mu_1-\int\varphi\,d\mu_2| : \varphi\text{ measurable},\ |\varphi|\le 1+V\}$ is the weighted total variation norm of the mission.
--
--   Iterating this contraction gives geometric ergodicity of a Markov chain or of the time-$h$ skeleton of a Markov process in $\|\cdot\|_{TV,\beta W}$. In the mission, Lemma A.1 needs exactly this for the diffusion $X$ with $W=V^\ell$.
--
--   **Formalization Note.** The weighted norm is the mission definition `tvNormWeighted` with weight $\beta W$; $\mu Q$ is `μ.bind Q`. Both the Lyapunov integral and the moment hypotheses are lower Lebesgue integrals.
-- source:
--   M. Hairer, J. C. Mattingly, Yet another look at Harris' ergodic theorem for Markov chains, Seminar on Stochastic Analysis, Random Fields and Applications VI (2011), https://arxiv.org/abs/0810.2777, Theorem 1.3 / Theorem 3.1 (Assumptions 1–2, metric ρ_β of eq. (3.1)); used in the proof of Lemma A.1 of the mission source.

import Mathlib
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GPhNGIDiffusion.EMError

theorem harris_weighted_tv {d : ℕ}
    (Q : EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d)) (hQm : Measurable Q)
    (hQp : ∀ x, IsProbabilityMeasure (Q x))
    (W : EthierKurtz.SDEState d → ℝ) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (γ K : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 < K)
    (hLyap : ∀ x, ∫⁻ y, ENNReal.ofReal (W y) ∂(Q x) ≤ ENNReal.ofReal (γ * W x + K))
    (R : ℝ) (hR : 2 * K / (1 - γ) < R) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (ν : Measure (EthierKurtz.SDEState d)) (hν : IsProbabilityMeasure ν)
    (hmin : ∀ x, W x ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ Q x A) :
    ∃ β ab : ℝ, 0 < β ∧ 0 < ab ∧ ab < 1 ∧
      ∀ μ₁ μ₂ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ₁ →
        IsProbabilityMeasure μ₂ →
        ∫⁻ y, ENNReal.ofReal (W y) ∂μ₁ < ∞ → ∫⁻ y, ENNReal.ofReal (W y) ∂μ₂ < ∞ →
        tvNormWeighted (fun y => β * W y) (μ₁.bind Q) (μ₂.bind Q) ≤
          ENNReal.ofReal ab *
            tvNormWeighted (fun y => β * W y) μ₁ μ₂ := by sorry

end GPhNGIDiffusion.EMError
