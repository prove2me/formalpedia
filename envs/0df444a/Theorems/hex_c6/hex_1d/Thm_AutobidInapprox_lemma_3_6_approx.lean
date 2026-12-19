-- Prove2me | Theorems.hex_c6.hex_1d.Thm_AutobidInapprox_lemma_3_6_approx
-- name    : AutobidInapprox.lemma_3_6_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:11.441818+00:00
-- url     : https://prove2.me/theorems/c61dabcb-d77a-5a89-9402-60e7327863d3
-- title:
--   Lemma 3.6 (label assignment) for $\beta$-approximate autobidding equilibria
-- statement:
--   This is the label assignment lemma (Lemma 3.6) for **approximate** autobidding equilibria (Definition 2.5), as asserted in Remark 2.7.
--
--   Let $\Sigma$ be a finite set of labels with $|\Sigma|\ge2$, and let $\eta>0$, $M\ge1$, $K>0$, $0\le\beta<1$. Consider the label assignment gadget (5): one autobidder per label, items $1,\dots,|\Sigma|+1$, and valuations
--
--   $$
--   \frac1\eta v_{\sigma j}=\begin{cases} M & j=\sigma,\\ 1 & j\neq\sigma,\ j\le|\Sigma|,\\ K & j=|\Sigma|+1,\end{cases}
--   $$
--
--   with multiplier cap $M$ and no reserve prices. Then:
--
--   1. **Completeness.** For every label $\sigma$, the multipliers $m_\sigma=M$ and $m_{\sigma'}=1$ for $\sigma'\neq\sigma$ are part of a $\beta$-approximate autobidding equilibrium.
--   2. **Soundness.** Every $\beta$-approximate autobidding equilibrium $(m,x)$ satisfies one of the following:
--      - every multiplier is small: $\displaystyle \max_\sigma m_\sigma\le\frac{M|\Sigma|+K}{(1-\beta)^2(|\Sigma|+K)}$; or
--      - some multiplier is at least $(1-\beta)M$, and the second highest multiplier $\bar m$ satisfies $\displaystyle \bar m\le\frac{M|\Sigma|+K}{(1-\beta)K}$.
--
--   For $\beta=0$ these are exactly the two bullets of Lemma 3.6. For $K\gg M|\Sigma|$ and small $\beta$, both bounds are $\approx 1$. So at most one label can be "activated", which is the soundness property the reduction of Section 3 relies on.
--
--   It combines the [exact Lemma 3.6](p2m:theorem/1eebe145-d222-57bc-ba0a-20c6e7a814bd) with [exact ⇒ approximate](p2m:theorem/7d165cca-3120-55b8-a4ed-339f675fe7b4), the [first-case bound](p2m:theorem/cb618780-c07d-55c5-b7f1-b734d424f12a), and the [second-case bound](p2m:theorem/f4876eef-3062-5e35-bbd6-7c453b5dc689).
--
--   **Formalization Note** Items are `Option L`, with `none` the shared item $|\Sigma|+1$. Under Definition 2.5 the case split is at $(1-\beta)M$ rather than $M$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.6 (p. 12) with its proof in Section A.2 (pp. 26-27), valuation profile (5), Definition 2.5 and Remark 2.7 (p. 11)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.6 (Label assignment) for approximate equilibria** (arXiv:2602.09110v1, Lemma 3.6,
p. 12, proof in Section A.2, pp. 26-27, transferred to Definition 2.5 as asserted in Remark 2.7).
For the valuation profile (5) with `η > 0`, `M ≥ 1`, `K > 0`, at least two labels, and
`0 ≤ β < 1`:
* for every label `σ`, the multipliers `m_σ = M`, `m_{σ'} = 1` (`σ' ≠ σ`) are part of a
  `β`-approximate autobidding equilibrium;
* every `β`-approximate autobidding equilibrium satisfies one of: every multiplier is at most
  `(M|L| + K)/((1 − β)²(|L| + K))`; or some multiplier is at least `(1 − β) M` and the second
  highest multiplier is at most `(M|L| + K)/((1 − β) K)`. -/
theorem lemma_3_6_approx {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L) :
    (∀ σ : L, ∃ x : L → Option L → ℝ,
      (labelGadget L η M K).IsApproxEquilibrium β (fun σ' => if σ' = σ then M else 1) x) ∧
    ∀ (m : L → ℝ) (x : L → Option L → ℝ), (labelGadget L η M K).IsApproxEquilibrium β m x →
      (∀ σ, (1 - β) ^ 2 * (Fintype.card L + K) * m σ ≤ M * Fintype.card L + K) ∨
      ((∃ σ, (1 - β) * M ≤ m σ) ∧
        (1 - β) * K * secondHighest m ≤ M * Fintype.card L + K) := by
  sorry

end AutobidInapprox
