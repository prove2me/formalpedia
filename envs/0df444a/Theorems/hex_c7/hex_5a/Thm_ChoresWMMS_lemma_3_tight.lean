-- Prove2me | Theorems.hex_c7.hex_5a.Thm_ChoresWMMS_lemma_3_tight
-- name    : ChoresWMMS.lemma_3_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:47:23.437827+00:00
-- url     : https://prove2.me/theorems/c75ac27f-c4fe-5a5e-9dc5-2f2e3a7c7f12
-- title:
--   Lemma 3 hard instances are tight: $\mathrm{WMMS}_i=w_i$ and $\mathrm{opt}(I_1),\mathrm{opt}(I_2)=f(\alpha)$
-- statement:
--   This is the exact analysis of the two hard instances in the proof of Lemma 3 (Section 6). It covers both "a direct calculation gives $\mathrm{WMMS}_1=w_1$ and $\mathrm{WMMS}_2=w_2$" and the claim that the best possible approximation ratio on each instance is exactly $f(\alpha)$.
--
--   Let $\alpha\ge1$ and $t>0$, so that $w_1=\alpha t$ and $w_2=t$, and let $f$ be the curve of Theorem 6.
--
--   1. If $1\le\alpha\le\sqrt2+1$, then the instance $I_1$ of Table 2 has $\mathrm{WMMS}_1=w_1$ and $\mathrm{WMMS}_2=w_2$. Its optimal approximation ratio is exactly
--   $$
--   \mathrm{opt}(I_1)=f(\alpha)=\min\Bigl\{1+\frac{w_2}{2w_1},\ \frac12+\frac{w_1}{2w_2}\Bigr\}.
--   $$
--   2. If $\alpha>\sqrt2+1$, then the instance $I_2$ of Table 3 has $\mathrm{WMMS}_1=w_1$ and $\mathrm{WMMS}_2=w_2$. Its optimal approximation ratio is exactly
--   $$
--   \mathrm{opt}(I_2)=f(\alpha)=\min\Bigl\{1+\frac{w_2}{w_1},\ \frac{w_1}{2w_2}\Bigr\}.
--   $$
--
--   Here $\mathrm{opt}(I)$ is the least $\rho\ge1$ such that some allocation $A$ satisfies $v_i(A_i)\le\rho\,\mathrm{WMMS}_i$ for both agents. Lemma 3 itself states only $\mathrm{opt}\ge f(\alpha)$. This result adds that the bound is attained, so $L_1$ and $L_2$ are the exact optimal ratios of $I_1$ and $I_2$.
--
--   **Formalization Note.** The instances are the published `lemma3I1 α t` and `lemma3I2 α t`, the curve is `twoAgentFormula`, and "the optimal ratio is $r$" is `IsOptimalRatio I r`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, proof of Lemma 3, pp. 19-20: Tables 2-5, 'A direct calculation gives WMMS1 = w1 and WMMS2 = w2', 'the best possible approximation ratio is min{1 + w2/(2w1), 1/2 + w1/(2w2)}' (L1) and 'min{1 + w2/w1, w1/(2w2)}' (L2)

import Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances

namespace ChoresWMMS

theorem lemma_3_tight (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) :
    (α ≤ Real.sqrt 2 + 1 →
      WMMS (lemma3I1 α t) 0 = α * t ∧ WMMS (lemma3I1 α t) 1 = t ∧
        IsOptimalRatio (lemma3I1 α t) (twoAgentFormula α)) ∧
    (Real.sqrt 2 + 1 < α →
      WMMS (lemma3I2 α t) 0 = α * t ∧ WMMS (lemma3I2 α t) 1 = t ∧
        IsOptimalRatio (lemma3I2 α t) (twoAgentFormula α)) := by sorry

end ChoresWMMS
