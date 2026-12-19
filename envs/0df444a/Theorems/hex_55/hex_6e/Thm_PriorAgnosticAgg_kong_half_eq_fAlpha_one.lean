-- Prove2me | Theorems.hex_55.hex_6e.Thm_PriorAgnosticAgg_kong_half_eq_fAlpha_one
-- name    : PriorAgnosticAgg.kong_half_eq_fAlpha_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:22:00.397869+00:00
-- url     : https://prove2.me/theorems/556e82b2-df67-5313-b6b8-f1a712c8d51b
-- title:
--   Kong et al. at $\hat\lambda=1/2$ is naive pooling $f_1$
-- statement:
--   Kong et al. (2024) propose the aggregator family of Eqn. (7),
--   $$f^{\hat\lambda}_{ap}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)} .$$
--   The paper tunes $\hat\lambda$ by a grid search with step $0.1$, in Table 2 with $\hat\mu=\frac{x_1+x_2}{2}$ and in Table 6 with $\hat\mu=\mu$. At the midpoint $\hat\lambda=\tfrac12$ of the grid, the exponent $2\hat\lambda-1$ vanishes, and the prior proxy drops out entirely. For every $\hat\mu\in\mathbb R$ and all reports $x_1,x_2\in(0,1)$,
--   $$f^{1/2}_{ap}(x_1,x_2)=\frac{x_1x_2}{x_1x_2+(1-x_1)(1-x_2)}=f_1(x_1,x_2),$$
--   the log-odds aggregator of Definition 3.1 with $\alpha=1$ (naive Bayesian pooling, which double counts the prior; footnote 3).
--
--   **Formalization Note** $f_\alpha$ is `fAlpha`; real powers are `Real.rpow`, with $r^0=1$ for every real $r$.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) and the grid search over λ (step 0.1), p. 13; Table 6, p. 23; Definition 3.1, p. 8; footnote 3, p. 9

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem kong_half_eq_fAlpha_one (μ x₁ x₂ : ℝ) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    (1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))
      = fAlpha 1 x₁ x₂ := by sorry
end PriorAgnosticAgg
