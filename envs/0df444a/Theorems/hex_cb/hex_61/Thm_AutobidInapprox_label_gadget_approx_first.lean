-- Prove2me | Theorems.hex_cb.hex_61.Thm_AutobidInapprox_label_gadget_approx_first
-- name    : AutobidInapprox.label_gadget_approx_first
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:44:07.792005+00:00
-- url     : https://prove2.me/theorems/cb618780-c07d-55c5-b7f1-b734d424f12a
-- title:
--   Lemma 3.6, first case, under $\beta$-approximate equilibria: $\max_\sigma m_\sigma\le (M|\Sigma|+K)/((1-\beta)^2(|\Sigma|+K))$
-- statement:
--   This is the first bullet of the label assignment lemma (Lemma 3.6) for **approximate** autobidding equilibria (Remark 2.7).
--
--   Let $\Sigma$ be a finite set of labels with $|\Sigma|\ge2$, and let $\eta>0$, $M\ge1$, $K>0$. The label assignment gadget (5) has one autobidder per label and items $1,\dots,|\Sigma|+1$, with valuations
--
--   $$
--   \frac1\eta v_{\sigma j}=\begin{cases} M & j=\sigma,\\ 1 & j\neq\sigma,\ j\le|\Sigma|,\\ K & j=|\Sigma|+1.\end{cases}
--   $$
--
--   Let $0\le\beta<1$ and let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5). If every multiplier is below $(1-\beta)M$, then for every $\sigma\in\Sigma$
--
--   $$
--   (1-\beta)^2\,(|\Sigma|+K)\,m_\sigma\le M|\Sigma|+K,\qquad\text{i.e.}\qquad \max_\sigma m_\sigma\le\frac{M|\Sigma|+K}{(1-\beta)^2(|\Sigma|+K)} .
--   $$
--
--   For $\beta=0$ this is the first bullet of Lemma 3.6: when the maximum multiplier is below $M$, it is at most $(M|\Sigma|+K)/(|\Sigma|+K)\approx1$ for $K\gg M$. Together with the [second-case bound](p2m:theorem/f4876eef-3062-5e35-bbd6-7c453b5dc689), it gives the soundness dichotomy of the label assignment gadget under Definition 2.5, as asserted in Remark 2.7.
--
--   It follows from the [minimal-multiplier bound](p2m:theorem/8ecef8c6-6941-544e-b5f4-1d8565b253dd) and the [approximate equal-multipliers step](p2m:theorem/cb3ac606-caaa-576c-b26a-1368f8f7ae87).
--
--   **Formalization Note** Items are `Option L`, with `none` the shared item $|\Sigma|+1$. Under Definition 2.5 the threshold is $(1-\beta)M$ rather than $M$; see the equal-multipliers step for why.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.6 first bullet (p. 12) with its proof in Section A.2 (pp. 26-27), valuation profile (5), Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Label assignment, first case, under approximate equilibria** (arXiv:2602.09110v1, Lemma 3.6,
first bullet, with its proof in Section A.2, pp. 26-27, and Remark 2.7). In any `β`-approximate
autobidding equilibrium (Definition 2.5) of the label assignment gadget (5) with `η > 0`, `M ≥ 1`,
`K > 0`, `0 ≤ β < 1` and at least two labels, if every multiplier is below `(1 − β) M`, then every
multiplier satisfies `(1 − β)² (|Σ| + K) m_σ ≤ M|Σ| + K`, i.e. the maximum multiplier is at most
`(M|Σ| + K)/((1 − β)²(|Σ| + K)) ≈ 1` when `K ≫ M|Σ|`. -/
theorem label_gadget_approx_first {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L)
    (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) (hlow : ∀ σ, m σ < (1 - β) * M) :
    ∀ σ, (1 - β) ^ 2 * (Fintype.card L + K) * m σ ≤ M * Fintype.card L + K := by
  sorry

end AutobidInapprox
