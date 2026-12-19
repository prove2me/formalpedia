-- Prove2me | Theorems.hex_9b.hex_5e.Thm_AutobidInapprox_label_gadget_no_label_equilibrium
-- name    : AutobidInapprox.label_gadget_no_label_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:53:30.189739+00:00
-- url     : https://prove2.me/theorems/9b5ec828-b6e7-5ffc-af9e-c08d16125445
-- title:
--   Label gadget equilibrium with no label set: common multiplier $(nM+K)/(n+K)$
-- statement:
--   This theorem makes concrete the remark after Corollary 4.4: "Lemma 4.3 makes allowance for i) setting none of the labels." The label assignment gadget has an exact equilibrium in which no label is activated.
--
--   The label assignment gadget (equation (5), Table 1) has $n=|\Sigma|$ label autobidders and $n+1$ items: item $\sigma'$ for each label, and one shared item. Autobidder $\sigma$ values item $\sigma'$ at $\eta M$ if $\sigma=\sigma'$ and at $\eta$ otherwise, and values the shared item at $\eta K$. The multiplier cap is $M$.
--
--   **Statement.** Let $n\ge2$, $\eta>0$, $M\ge1$ and $K\ge0$. Every label autobidder uses the same multiplier
--   $$
--   m_\sigma = \frac{nM+K}{n+K} = 1 + \frac{n(M-1)}{n+K},
--   $$
--   each label autobidder wins its own item $\sigma$, and the shared item is split evenly, $x_{\sigma,\text{shared}} = 1/n$. This is an autobidding equilibrium (Definition 2.1). Its welfare and revenue are both
--   $$
--   \mathrm{LWel}(x) = \mathrm{Revenue}(m) = \eta\,(nM+K).
--   $$
--
--   No label is set high: every multiplier, in particular the second highest one, equals $1+n(M-1)/(n+K) < 1+nM/K$. So this equilibrium falls in the "sound" regime of Lemma 4.3. It also shows that the bound $M|\Sigma|/K+1$ used in the definition of $\mathcal T_{\mathrm{sound},i}$ and in inequality (15) is attained up to lower-order terms.
--
--   **Formalization Note** The gadget is `labelGadget L η M K` for a finite type `L` of labels with at least two elements. The shared item is `none`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, remark after Corollary 4.4 (p. 20), Lemma 4.3 and inequality (15) (pp. 19-20, 32), label assignment gadget equation (5) and Table 1 (p. 12), Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **No label set** (arXiv:2602.09110v1, remark after Corollary 4.4, p. 20: "Lemma 4.3 makes
allowance for i) setting none of the labels"). In the label assignment gadget with `n = |Σ| ≥ 2`
labels, the uniform multiplier `(nM + K)/(n + K)` with each label winning its own item and the
shared item split evenly is an autobidding equilibrium, of welfare and revenue `η(nM + K)`. -/
theorem label_gadget_no_label_equilibrium (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∃ x : L → Option L → ℝ,
      (labelGadget L η M K).IsEquilibrium
        (fun _ => ((Fintype.card L : ℝ) * M + K) / ((Fintype.card L : ℝ) + K)) x ∧
      (labelGadget L η M K).welfare x = η * ((Fintype.card L : ℝ) * M + K) ∧
      (labelGadget L η M K).revenue
        (fun _ => ((Fintype.card L : ℝ) * M + K) / ((Fintype.card L : ℝ) + K)) x =
        η * ((Fintype.card L : ℝ) * M + K) := by
  sorry

end AutobidInapprox
