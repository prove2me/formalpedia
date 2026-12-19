-- Prove2me | Theorems.hex_6a.hex_28.Thm_AutobidInapprox_label_gadget_dichotomy_approx
-- name    : AutobidInapprox.label_gadget_dichotomy_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:59:32.267498+00:00
-- url     : https://prove2.me/theorems/6a2802ac-99b2-5ab6-b0f6-277b520ddb63
-- title:
--   Label gadget under $\beta$-approximate equilibria: each $m_\sigma\in[1,1+\epsilon']\cup[(1-\beta)M,M]$, at most one high
-- statement:
--   This is the step of Section 3.2 (p. 14) that turns Lemma 3.6 into a clean Boolean encoding: "for any $K\ge M|\Sigma|/\epsilon'$, Lemma 3.6 implies that every multiplier in the label assignment satisfies $m_{u,\sigma}\in[1,1+\epsilon']\cup\{M\}$". Here it is stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). The value $M$ is replaced by the interval $[(1-\beta)M,M]$, and the condition on $K$ absorbs the factors $(1-\beta)$.
--
--   Let $L$ be a finite set of labels with $|L|\ge2$, and consider the label-assignment gadget (valuation profile (5)) with scale $\eta>0$, multiplier cap $M\ge1$ and parameter $K>0$. Let $0\le\beta<1$ and $\epsilon'\in\mathbb R$, and suppose $K$ is large enough that
--
--   $$
--   M|L|+K\le(1-\beta)^2(|L|+K)(1+\epsilon')\qquad\text{and}\qquad M|L|+K\le(1-\beta)K(1+\epsilon').
--   $$
--
--   Then every $\beta$-approximate autobidding equilibrium $(m,x)$ of the gadget satisfies:
--
--   1. every multiplier is either low or high: for each label $\sigma$, $m_\sigma\le1+\epsilon'$ or $m_\sigma\ge(1-\beta)M$;
--   2. if moreover $1+\epsilon'<(1-\beta)M$, then at most one label is high: whenever $\sigma\neq\sigma'$ and $m_\sigma\ge(1-\beta)M$, we have $m_{\sigma'}\le1+\epsilon'$.
--
--   Thus the gadget encodes an assignment of at most one label, with "True" read as $m\ge(1-\beta)M$ and "False" as $m\le1+\epsilon'$. These are exactly the input conditions of the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb). It is derived from the [approximate Lemma 3.6](p2m:theorem/c61dabcb-d77a-5a89-9402-60e7327863d3).
--
--   **Formalization Note** The gadget is `labelGadget L η M K`. Its autobidders are the labels; its items are the labels together with the shared item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.2, p. 14 ('for any K >= M|Sigma|/eps', Lemma 3.6 implies that every multiplier in the label assignment satisfies m in [1, 1+eps'] U {M}'); Lemma 3.6 (p. 12); Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Label assignment dichotomy for approximate equilibria** (arXiv:2602.09110v1, Section 3.2,
p. 14: "for any `K ≥ M|Σ|/ε′`, Lemma 3.6 implies that every multiplier in the label assignment
satisfies `m_{u,σ} ∈ [1, 1 + ε′] ∪ {M}`"; Lemma 3.6; Definition 2.5 and Remark 2.7). In every
`β`-approximate equilibrium of the label-assignment gadget, if `K` is large enough that
`M|L| + K ≤ (1 − β)²(|L| + K)(1 + ε′)` and `M|L| + K ≤ (1 − β) K (1 + ε′)`, then every multiplier
is either at most `1 + ε′` or at least `(1 − β) M`; and if moreover `1 + ε′ < (1 − β) M`, then at
most one label has a high multiplier. -/
theorem label_gadget_dichotomy_approx {L : Type} [Fintype L] (η M K β ε' : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L)
    (hK1 : M * Fintype.card L + K ≤ (1 - β) ^ 2 * (Fintype.card L + K) * (1 + ε'))
    (hK2 : M * Fintype.card L + K ≤ (1 - β) * K * (1 + ε'))
    (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) :
    (∀ σ, m σ ≤ 1 + ε' ∨ (1 - β) * M ≤ m σ) ∧
      (1 + ε' < (1 - β) * M → ∀ σ σ', σ ≠ σ' → (1 - β) * M ≤ m σ → m σ' ≤ 1 + ε') := by
  sorry

end AutobidInapprox
