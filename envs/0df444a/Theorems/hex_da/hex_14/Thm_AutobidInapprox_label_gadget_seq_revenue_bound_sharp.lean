-- Prove2me | Theorems.hex_da.hex_14.Thm_AutobidInapprox_label_gadget_seq_revenue_bound_sharp
-- name    : AutobidInapprox.label_gadget_seq_revenue_bound_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:14:20.527035+00:00
-- url     : https://prove2.me/theorems/da14324f-ec52-52ab-8a0b-f13aaadc6980
-- title:
--   Label gadget revenue $\eta(|\Sigma|M+K)+|\Sigma|\beta$ is attained
-- statement:
--   This theorem shows that the RoS slack term $n\beta$ in the label-gadget revenue bound `label_gadget_seq_revenue_bound` cannot be dropped. That bound refines the first term $\eta\,d(|\Sigma|M+K)$ of (16) in the proof of Theorem 4.5.
--
--   The label assignment gadget (equation (5), Table 1) has $n=|\Sigma|$ label autobidders and $n+1$ items: item $\sigma'$ for each label, and one shared item. Autobidder $\sigma$ values item $\sigma'$ at $\eta M$ if $\sigma=\sigma'$ and at $\eta$ otherwise, and values the shared item at $\eta K$.
--
--   **Statement.** Let $n\ge2$, $\eta>0$, $M\ge1$, $K\ge0$, $T\ge1$, and
--   $$
--   \beta = \frac{(M-1)\eta K}{n}.
--   $$
--   Consider the constant sequence in which every label uses multiplier $M$, wins its own item, and receives a $1/n$ share of the shared item. It is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), and its average revenue is exactly
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Revenue}(m^{(t)}) = \eta\,(nM+K) + n\beta .
--   $$
--
--   Each label pays $M\eta$ for its own item and $M\eta K/n$ for its share of the shared item. It thus overpays by exactly $(M-1)\eta K/n=\beta$ relative to its value $\eta M+\eta K/n$. The revenue therefore exceeds the total item value $\eta(nM+K)$ by the full slack $n\beta$.
--
--   **Formalization Note** The gadget is `labelGadget L η M K` for a finite type `L` with at least two elements. The shared item is `none`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (p. 32, first term of (16)), Definition 4.1 (pp. 18-19), label assignment gadget equation (5) and Table 1 (p. 12)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The RoS slack term in the label-gadget revenue bound is attained** (arXiv:2602.09110v1,
proof of Theorem 4.5, p. 32, first term of (16); sharpness of `label_gadget_seq_revenue_bound`).
In the label assignment gadget with `n = |Σ| ≥ 2` labels and `β = (M − 1)ηK/n`, the constant
sequence in which every label uses multiplier `M`, wins its own item and receives a `1/n` share of
the shared item satisfies Definition 4.1, and its average revenue is exactly `η(nM + K) + nβ`. -/
theorem label_gadget_seq_revenue_bound_sharp (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 ≤ K) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ),
      (labelGadget L η M K).IsSecondPriceSeq T ((M - 1) * η * K / Fintype.card L) m x ∧
      (labelGadget L η M K).seqRevenue T m x =
        η * ((Fintype.card L : ℝ) * M + K) +
          (Fintype.card L : ℝ) * ((M - 1) * η * K / Fintype.card L) := by
  sorry

end AutobidInapprox
