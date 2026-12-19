-- Prove2me | Theorems.hex_8a.hex_0d.Thm_AutobidInapprox_incumbent_item_approx_low
-- name    : AutobidInapprox.incumbent_item_approx_low
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:10:59.621932+00:00
-- url     : https://prove2.me/theorems/8a0da52f-c3c7-52fb-b0e6-5137d7899369
-- title:
--   Lemma 3.13 (second case) under $\beta$-approximate equilibria: the edge autobidder wins most of the incumbent item
-- statement:
--   This is the second case of Lemma 3.13 carried over to $\beta$-approximate autobidding equilibria (Definition 2.5), as claimed in Remark 2.7.
--
--   In the edge gadget of Tables 4 and 5, the edge autobidder values the edge item at $1+\varepsilon$ and the incumbent edge item at $(1+\varepsilon)/M$. The incumbent edge autobidder values the incumbent edge item at $1$. The autobidders with multipliers $m_{e,\sigma}$ value the edge item at $1/M$.
--
--   Lemma 3.13 states that if $m_{e,\sigma}\le1+\varepsilon$ for all labels $\sigma$, then in an exact equilibrium the edge autobidder exclusively wins the incumbent edge item.
--
--   Let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of an instance containing the edge gadget, where
--   $$0\le\beta,\qquad \beta(1+\varepsilon)<\varepsilon,\qquad 1+\beta<M,$$
--   and suppose $m_{e,\sigma}\le1+\varepsilon$ for every $\sigma\in\Sigma$. Then the fraction $x$ of the incumbent edge item obtained by the edge autobidder satisfies
--   $$x\ \ge\ \min\Big\{1,\ (1-\beta)^2(1+\varepsilon)\Big(\frac1{1+\beta}-\frac1M\Big)\Big\}.$$
--   As $\beta\to0$ and $M\to\infty$ the bound tends to $1$. So the dichotomy of Lemma 3.13, between incumbent winning and edge autobidder winning, survives approximately. This is what the welfare and revenue accounting (9) requires.
--
--   **Formalization Note** The gadget is the structure `EdgeGadget`. The proof uses `AutobidInapprox.edge_item_approx`: the edge autobidder wins the whole edge item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.13 (p. 16, proof pp. 29-30), Tables 4-5 (pp. 14-16), Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma 3.13, second case, under approximate equilibria** (arXiv:2602.09110v1, Lemma 3.13,
p. 16 and proof pp. 29-30, and Remark 2.7). In an instance containing the edge gadget of Tables 4
and 5, let `(m, x)` be a `β`-approximate autobidding equilibrium (Definition 2.5) with `0 ≤ β`,
`β(1 + ε) < ε` and `1 + β < M`. If `m_{e,σ} ≤ 1 + ε` for every label `σ`, then the edge autobidder
obtains at least a `min{1, (1−β)²(1+ε)(1/(1+β) − 1/M)}` fraction of the incumbent edge item
(for `β = 0` the paper shows it obtains all of it). -/
theorem incumbent_item_approx_low {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M) (m : N → ℝ) (x : N → S → ℝ)
    (h : I.IsApproxEquilibrium β m x) (hlow : ∀ σ, m (c σ) ≤ 1 + ε) :
    min 1 ((1 - β) ^ 2 * (1 + ε) * (1 / (1 + β) - 1 / I.M)) ≤ x edgeB incItem := by
  sorry

end AutobidInapprox
