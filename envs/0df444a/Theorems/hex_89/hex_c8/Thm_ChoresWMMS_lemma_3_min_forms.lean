-- Prove2me | Theorems.hex_89.hex_c8.Thm_ChoresWMMS_lemma_3_min_forms
-- name    : ChoresWMMS.lemma_3_min_forms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:26:48.822407+00:00
-- url     : https://prove2.me/theorems/89c89a90-0201-5a8c-97f9-5ac18d568a0e
-- title:
--   Lemma 3: $\min\{1+\frac1{2\alpha},\frac12+\frac\alpha2\}=L_1(\alpha)$ and $\min\{1+\frac1\alpha,\frac\alpha2\}=L_2(\alpha)$
-- statement:
--   This verifies the two closed forms stated in the proof of Lemma 3 (Section 6, p. 19), where the best approximation ratios on the hard instances $I_1$ and $I_2$ are rewritten as piecewise functions of $\alpha=w_1/w_2\ge1$.
--
--   1. **Instance $I_1$.** For $1\le\alpha\le\sqrt2+1$,
--   $$
--   \min\Big\{1+\frac{w_2}{2w_1},\ \frac12+\frac{w_1}{2w_2}\Big\}=\min\Big\{1+\frac1{2\alpha},\ \frac12+\frac\alpha2\Big\}=L_1(\alpha)=
--   \begin{cases}\frac12+\frac\alpha2,&1\le\alpha<\frac{\sqrt5+1}2,\\[2pt] 1+\frac1{2\alpha},&\frac{\sqrt5+1}2\le\alpha\le\sqrt2+1.\end{cases}
--   $$
--   2. **Instance $I_2$.** For $\alpha>\sqrt2+1$,
--   $$
--   \min\Big\{1+\frac{w_2}{w_1},\ \frac{w_1}{2w_2}\Big\}=\min\Big\{1+\frac1\alpha,\ \frac\alpha2\Big\}=L_2(\alpha)=
--   \begin{cases}\frac\alpha2,&\sqrt2+1<\alpha\le\sqrt3+1,\\[2pt] 1+\frac1\alpha,&\alpha>\sqrt3+1.\end{cases}
--   $$
--
--   In both cases the right-hand side agrees with the function $f(\alpha)$ of Theorem 6, which is how "Combining $L_1(\alpha)$ and $L_2(\alpha)$, Lemma 3 is proved."
--
--   **Formalization Note** The right-hand sides are written as `twoAgentFormula α`, the platform's definition of $f(\alpha)$. Its breakpoints use $f(\alpha)=\alpha/2$ at $\alpha=\sqrt2+1$ and $f(\alpha)=1+1/\alpha$ at $\alpha=\sqrt3+1$. At both breakpoints the two neighbouring pieces coincide, so the half-open conventions of $L_1$, $L_2$ and $f$ give the same value.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, proof of Lemma 3, p. 19: 'Thus, on instance I1, the best possible approximation ratio is min{1 + w2/(2w1), 1/2 + w1/(2w2)}, or alternatively, L1(alpha) = 1/2 + alpha/2 for 1 <= alpha < (sqrt5+1)/2, 1 + 1/(2alpha) for (sqrt5+1)/2 <= alpha <= sqrt2+1' and 'the best possible approximation is min{1 + w2/w1, w1/(2w2)}, or alternatively, L2(alpha) = alpha/2 for sqrt2+1 < alpha <= sqrt3+1, 1 + 1/alpha for alpha > sqrt3+1.'

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

theorem lemma_3_min_forms (α : ℝ) (hα : 1 ≤ α) :
    (α ≤ Real.sqrt 2 + 1 →
      min (1 + 1 / (2 * α)) (1 / 2 + α / 2) = twoAgentFormula α) ∧
    (Real.sqrt 2 + 1 < α →
      min (1 + 1 / α) (α / 2) = twoAgentFormula α) := by sorry

end ChoresWMMS
