-- Prove2me | Theorems.hex_60.hex_64.Thm_AutobidInapprox_incumbent_item_low_robust_approx
-- name    : AutobidInapprox.incumbent_item_low_robust_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:08:02.081163+00:00
-- url     : https://prove2.me/theorems/6064570a-dfb2-51a2-9587-42341b771c07
-- title:
--   Lemma 3.13 (second case), robust, under $\beta$-approximate equilibria: all $m_{e,\sigma}\le1+\delta$ gives edge share $\ge\min\{1,(1-\beta)^2(\frac{1+\epsilon}{1+\beta}-\frac{1+\delta}M)\}$
-- statement:
--   This is a **robust** form of the [second case of Lemma 3.13 under approximate equilibria](p2m:theorem/8a0da52f-c3c7-52fb-b0e6-5137d7899369). The label multipliers only need $m_{e,\sigma}\le1+\delta$ for a parameter $\delta\ge0$ that may differ from the gadget parameter $\varepsilon$. This is what the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb) delivers for a violated edge constraint: $(1-\beta)^3m\le1+2\delta'$.
--
--   In the edge gadget of Tables 4 and 5:
--
--   1. the edge autobidder values the edge item at $1+\varepsilon$ and the incumbent edge item at $(1+\varepsilon)/M$;
--   2. the incumbent edge autobidder values the incumbent edge item at $1$;
--   3. the autobidders with multipliers $m_{e,\sigma}$ value the edge item at $1/M$.
--
--   Let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of an instance containing the edge gadget, where
--
--   $$
--   0\le\beta,\qquad \beta(1+\varepsilon)<\varepsilon,\qquad 1+\beta<M,\qquad \delta\ge0,\qquad (1+\beta)(1+\delta)<(1+\varepsilon)M,
--   $$
--
--   and suppose $m_{e,\sigma}\le1+\delta$ for every $\sigma\in\Sigma$. Then the fraction $x$ of the incumbent edge item obtained by the edge autobidder satisfies
--
--   $$
--   x\ \ge\ \min\Big\{1,\ (1-\beta)^2\Big(\frac{1+\varepsilon}{1+\beta}-\frac{1+\delta}M\Big)\Big\}.
--   $$
--
--   For $\delta=\varepsilon$ this is the non-robust bound. As $\beta\to0$ and $M\to\infty$ the bound tends to $1$, so the edge autobidder takes essentially all of the incumbent item when no label satisfies the edge.
--
--   **Formalization Note** The gadget is the structure `EdgeGadget`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.13 (p. 16, proof pp. 29-30), Tables 4-5 (pp. 14-16), Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma 3.13, second case, robust form, under approximate equilibria** (arXiv:2602.09110v1,
Lemma 3.13, p. 16 and proof pp. 29-30, and Remark 2.7). In an instance containing the edge gadget of
Tables 4 and 5, let `(m, x)` be a `β`-approximate autobidding equilibrium (Definition 2.5) with
`0 ≤ β`, `β(1 + ε) < ε` and `1 + β < M`. If `m_{e,σ} ≤ 1 + δ` for every label `σ` (an
approximately "False" edge constraint; `δ ≥ 0` need not equal the gadget parameter `ε`) and
`(1 + β)(1 + δ) < (1 + ε) M`, then the edge autobidder obtains at least a
`min{1, (1−β)²((1+ε)/(1+β) − (1+δ)/M)}` fraction of the incumbent edge item. -/
theorem incumbent_item_low_robust_approx {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β δ : ℝ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M) (hδ : 0 ≤ δ)
    (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M) (m : N → ℝ) (x : N → S → ℝ)
    (h : I.IsApproxEquilibrium β m x) (hlow : ∀ σ, m (c σ) ≤ 1 + δ) :
    min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) ≤ x edgeB incItem := by
  sorry

end AutobidInapprox
