-- Prove2me | Theorems.hex_cb.hex_3a.Thm_AutobidInapprox_label_gadget_approx_spread
-- name    : AutobidInapprox.label_gadget_approx_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:41:48.269487+00:00
-- url     : https://prove2.me/theorems/cb3ac606-caaa-576c-b26a-1368f8f7ae87
-- title:
--   Label assignment, first case, under $\beta$-approximate equilibria: multipliers below $(1-\beta)M$ agree up to a factor $1-\beta$
-- statement:
--   This is the "all multipliers are equal" step of the label assignment lemma (Lemma 3.6, first case) for **approximate** autobidding equilibria (Remark 2.7).
--
--   Let $\Sigma$ be a finite set of labels, and let $\eta>0$, $M\ge1$, $K>0$. The label assignment gadget (5) has one autobidder per label $\sigma\in\Sigma$ and items $1,\dots,|\Sigma|,|\Sigma|+1$, with valuations
--
--   $$
--   \frac1\eta v_{\sigma j}=\begin{cases} M & j=\sigma,\\ 1 & j\neq\sigma,\ j\le|\Sigma|,\\ K & j=|\Sigma|+1,\end{cases}
--   $$
--
--   multiplier cap $M$, and no reserve prices. Let $0\le\beta<1$ and let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5).
--
--   If every multiplier is below $(1-\beta)M$, i.e. $m_\sigma<(1-\beta)M$ for all $\sigma$, then all multipliers agree up to a factor $1-\beta$:
--
--   $$
--   (1-\beta)\,m_{\sigma'}\le m_\sigma\qquad\text{for all }\sigma,\sigma'\in\Sigma .
--   $$
--
--   For $\beta=0$ this is exactly the step in the paper's proof (Section A.2). If $\max_\sigma m_\sigma<M$, each item $j\le|\Sigma|$ is won exclusively by autobidder $j$, so a bidder whose multiplier is below the maximum has a slack RoS constraint. That contradicts maximal pacing, so all multipliers are equal.
--
--   Combined with the [minimal-multiplier bound](p2m:theorem/8ecef8c6-6941-544e-b5f4-1d8565b253dd), it carries the first case of Lemma 3.6 over to Definition 2.5: all multipliers are at most $(M|\Sigma|+K)/((1-\beta)^2(|\Sigma|+K))$.
--
--   **Formalization Note** Items are `Option L`, with `none` the shared item $|\Sigma|+1$. The threshold $(1-\beta)M$ replaces the paper's $M$ because the approximate near-top condition lets a bidder win part of another bidder's item once its multiplier reaches $(1-\beta)M$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.6 (p. 12) with its proof in Section A.2 (pp. 26-27, first case: 'all autobidders' multipliers are equal'), valuation profile (5), Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Label assignment, first case: multipliers are (approximately) equal** (arXiv:2602.09110v1,
Lemma 3.6, proof in Section A.2, pp. 26-27, and Remark 2.7). In any `β`-approximate autobidding
equilibrium (Definition 2.5) of the label assignment gadget (5) with `η > 0`, `M ≥ 1`, `K > 0`,
`0 ≤ β < 1`, if every multiplier is below `(1 − β) M`, then any two multipliers are within a factor
`1 − β` of each other: `(1 − β) m_{σ'} ≤ m_σ`. For `β = 0` this is the paper's step "all
autobidders' multipliers are equal" when `max_σ m_σ < M`. -/
theorem label_gadget_approx_spread {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) (hlow : ∀ σ, m σ < (1 - β) * M) :
    ∀ σ σ', (1 - β) * m σ' ≤ m σ := by
  sorry

end AutobidInapprox
