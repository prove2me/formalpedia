-- Prove2me | Theorems.hex_81.hex_0b.Thm_PriorAgnosticAgg_fAlpha_diagonal
-- name    : PriorAgnosticAgg.fAlpha_diagonal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:40:19.671984+00:00
-- url     : https://prove2.me/theorems/810bc7f4-02b0-5ebb-a6f8-8c52f7abb2e0
-- title:
--   $f_\alpha(x,x)=x$ iff $\alpha=\tfrac12$; $\alpha>\tfrac12$ extremizes agreeing forecasts
-- statement:
--   **The parameter $\alpha$ on the diagonal: unanimity and extremization.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2$. When both experts report the same forecast $x$,
--   $$f_\alpha(x,x)=\frac{1}{1+\left(\frac{1-x}{x}\right)^{2\alpha}}\qquad(x\in(0,1)).$$
--   Then:
--
--   1. **Unanimity holds only at $\alpha=\tfrac12$:** $f_\alpha(x,x)=x$ for every $x\in[0,1]$ if and only if $\alpha=\tfrac12$;
--   2. **$\alpha>\tfrac12$ extremizes:** for every $x\in(\tfrac12,1)$,
--   $$x<f_\alpha(x,x)\iff\alpha>\tfrac12 .$$
--   By the symmetry $f_\alpha(1-x_1,1-x_2)=1-f_\alpha(x_1,x_2)$, for $x\in(0,\tfrac12)$ the inequality reverses.
--
--   This makes precise the paper's interpretation of $\alpha$ as a "trust weight" (p. 9). With $\alpha>\tfrac12$, two agreeing experts are treated as independent evidence and their common forecast is pushed toward the extreme; with $\alpha<\tfrac12$ it is pulled toward $\tfrac12$. The optimized values $\alpha=0.585$ (Theorem 3.2) and $\alpha=0.5168$ (Proposition 3.5) both lie in the extremizing range, while naive pooling $\alpha=1$ is the most aggressive member considered.
--
--   **Formalization Note** `fAlpha α` is the platform definition; real powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8) and the discussion of the parameter α (p. 9); Theorem 3.2 (α = 0.585) and Proposition 3.5 (α = 0.5168)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem fAlpha_diagonal (α : ℝ) :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, fAlpha α x x = x) ↔ α = 1 / 2) ∧
      (∀ x : ℝ, 1 / 2 < x → x < 1 → (x < fAlpha α x x ↔ 1 / 2 < α)) := by sorry
end PriorAgnosticAgg
