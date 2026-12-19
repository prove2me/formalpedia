-- Prove2me | Theorems.hex_8e.hex_ce.Thm_AutobidInapprox_label_gadget_approx_min
-- name    : AutobidInapprox.label_gadget_approx_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:38:56.129567+00:00
-- url     : https://prove2.me/theorems/8ecef8c6-6941-544e-b5f4-1d8565b253dd
-- title:
--   Label assignment, first case, under $\beta$-approximate equilibria: $(1-\beta)(|\Sigma|+K)\min_\sigma m_\sigma\le M|\Sigma|+K$
-- statement:
--   This is the first case of the label assignment lemma (Lemma 3.6) for **approximate** autobidding equilibria (Remark 2.7).
--
--   Let $\Sigma$ be a finite set of labels with $|\Sigma|\ge 2$, and let $\eta>0$, $M\ge 1$, $K>0$. The label assignment gadget (5) has one autobidder per label $\sigma\in\Sigma$ and items $1,\dots,|\Sigma|,|\Sigma|+1$, with valuations
--
--   $$
--   \frac1\eta v_{\sigma j}=\begin{cases} M & j=\sigma,\\ 1 & j\neq\sigma,\ j\le|\Sigma|,\\ K & j=|\Sigma|+1,\end{cases}
--   $$
--
--   multiplier cap $M$, and no reserve prices.
--
--   Let $\beta<1$ and let $(m,x)$ be any $\beta$-approximate autobidding equilibrium of this instance (Definition 2.5). If $\sigma_0$ has a minimal multiplier, i.e. $m_{\sigma_0}\le m_\sigma$ for all $\sigma\in\Sigma$, then
--
--   $$
--   (1-\beta)\,(|\Sigma|+K)\,m_{\sigma_0}\;\le\;M|\Sigma|+K .
--   $$
--
--   In the first case of Lemma 3.6 the paper shows that all multipliers are equal, to some $m_u$. There the inequality becomes the approximate form of the paper's identity $\eta(M|\Sigma|+K)=\eta(|\Sigma|m_u+Km_u)$:
--
--   $$
--   m_u\le\frac{M|\Sigma|+K}{(1-\beta)(|\Sigma|+K)}\approx 1\quad\text{when }K\gg M|\Sigma|.
--   $$
--
--   This complements the [second-case bound for approximate equilibria](p2m:theorem/f4876eef-3062-5e35-bbd6-7c453b5dc689) and the [exact Lemma 3.6](p2m:theorem/1eebe145-d222-57bc-ba0a-20c6e7a814bd). It quantifies how Remark 2.7 carries the label assignment gadget over to Definition 2.5.
--
--   **Formalization Note** Items are `Option L`, with `none` the shared item $|\Sigma|+1$. The hypothesis $|\Sigma|\ge2$ is needed: with a single label, the lone bidder faces no competition and pays nothing.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.6 (p. 12) with its proof in Section A.2 (pp. 26-27, first case: eta(M|Sigma|+K) = eta(|Sigma| m_u + K m_u)), valuation profile (5), Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Label assignment, first case, under approximate equilibria** (arXiv:2602.09110v1, Lemma 3.6,
proof in Section A.2, p. 26-27, and Remark 2.7). In any `β`-approximate autobidding equilibrium
(Definition 2.5) of the label assignment gadget (5) with `η > 0`, `M ≥ 1`, `K > 0`, `β < 1` and
at least two labels, a minimal multiplier `m_{σ₀}` satisfies
`(1 − β)(|Σ| + K) m_{σ₀} ≤ M|Σ| + K`. When all multipliers are equal (the first case of
Lemma 3.6), this is the bound `m ≤ (M|Σ| + K)/((1 − β)(|Σ| + K))`. -/
theorem label_gadget_approx_min {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ : β < 1) (hL : 2 ≤ Fintype.card L) (m : L → ℝ)
    (x : L → Option L → ℝ) (h : (labelGadget L η M K).IsApproxEquilibrium β m x) (σ₀ : L)
    (hmin : ∀ σ, m σ₀ ≤ m σ) :
    (1 - β) * (Fintype.card L + K) * m σ₀ ≤ M * Fintype.card L + K := by
  sorry

end AutobidInapprox
