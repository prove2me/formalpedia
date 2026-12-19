-- Prove2me | Theorems.hex_65.hex_6f.Thm_AutobidInapprox_label_gadget_seq_revenue_bound_tight
-- name    : AutobidInapprox.label_gadget_seq_revenue_bound_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:19:34.501082+00:00
-- url     : https://prove2.me/theorems/656fe125-1f8c-55be-9f76-4de40f1ba95e
-- title:
--   Label gadget revenue $\eta(|\Sigma|M+K)+|\Sigma|\beta$ is attained for every $|\Sigma|\beta\le(M-1)\eta K$
-- statement:
--   This theorem shows that the label-gadget revenue bound `label_gadget_seq_revenue_bound` is tight for every admissible RoS slack $\beta$, not only at one particular value. That bound refines the first term $\eta\,d(|\Sigma|M+K)$ of (16) in the proof of Theorem 4.5.
--
--   The label assignment gadget (equation (5), Table 1) has $n=|\Sigma|$ label autobidders and $n+1$ items: item $\sigma'$ for each label, and one shared item. Autobidder $\sigma$ values item $\sigma'$ at $\eta M$ if $\sigma=\sigma'$ and at $\eta$ otherwise, and values the shared item at $\eta K$.
--
--   **Statement.** Let $n\ge2$, $\eta>0$, $M\ge1$, $K\ge0$, $T\ge1$, and let $\beta$ satisfy $0\le n\beta\le (M-1)\eta K$. Put
--   $$
--   t = \frac{nM\eta + K\eta + n\beta}{\eta\,(n+K)} \in [1,M].
--   $$
--   Consider the constant sequence in which every label uses multiplier $t$, wins its own item, and receives a $1/n$ share of the shared item. It is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), and its average revenue is exactly
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Revenue}(m^{(t)}) = \eta\,(nM+K) + n\beta .
--   $$
--
--   In particular, for the choice $\beta=\eta M$ made in the proof of Theorem 4.5, the hypothesis $n\beta\le(M-1)\eta K$ reads $K\ge nM/(M-1)$. This holds for the source's $K=\lambda M(|\Sigma|-1)/\epsilon$ whenever $\lambda(|\Sigma|-1)(M-1)\ge \epsilon|\Sigma|$. Then the label-gadget revenue exceeds the term $\eta(|\Sigma|M+K)$ of (16) by $|\Sigma|\eta M$. The case $\beta=0$ recovers the equilibrium of `label_gadget_no_label_equilibrium`.
--
--   **Formalization Note** The gadget is `labelGadget L η M K` for a finite type `L` with at least two elements. The shared item is `none`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (pp. 32-33, first term of (16) and parameter choice β = ηM, K = λM(|Σ|-1)/ε), Definition 4.1 (pp. 18-19), label assignment gadget equation (5) and Table 1 (p. 12)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The label-gadget revenue bound is tight for every admissible slack** (arXiv:2602.09110v1,
proof of Theorem 4.5, p. 32, first term of (16); tightness of `label_gadget_seq_revenue_bound`).
In the label assignment gadget with `n = |Σ| ≥ 2` labels, for every `β` with
`0 ≤ nβ ≤ (M − 1)ηK`, the constant sequence in which every label uses the common multiplier
`t = (nMη + Kη + nβ)/(η(n + K))`, wins its own item and receives a `1/n` share of the shared item
satisfies Definition 4.1, and its average revenue is exactly `η(nM + K) + nβ`. -/
theorem label_gadget_seq_revenue_bound_tight (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K β : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hβK : (Fintype.card L : ℝ) * β ≤ (M - 1) * η * K) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ),
      (labelGadget L η M K).IsSecondPriceSeq T β m x ∧
      (labelGadget L η M K).seqRevenue T m x =
        η * ((Fintype.card L : ℝ) * M + K) + (Fintype.card L : ℝ) * β := by
  sorry

end AutobidInapprox
