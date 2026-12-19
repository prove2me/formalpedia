-- Prove2me | Theorems.hex_86.hex_6e.Thm_AutobidInapprox_label_gadget_forced_revenue
-- name    : AutobidInapprox.label_gadget_forced_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:13:31.515721+00:00
-- url     : https://prove2.me/theorems/866ecd20-422d-518e-8373-ba7bff995b7b
-- title:
--   Every second-price sequence pays at least $\eta(K+|\Sigma|)$ for a label assignment gadget
-- statement:
--   The label assignment gadget (equation (5), Table 1, p. 12) has $|\Sigma|$ label autobidders and $|\Sigma|+1$ items, with values scaled by $\eta\ge0$:
--
--   - autobidder $\sigma$ values its own item $\sigma$ at $\eta M$;
--   - it values every other label item at $\eta$;
--   - it values the extra item $|\Sigma|+1$ at $\eta K$.
--
--   The proof of [Lemma 4.3](p2m:theorem/ef8b9815-6f21-53e7-a8bb-650677045c3c) uses that "the total payment in each round is at least $K\bar m^{(t)}$". This lemma records the unconditional part of that observation.
--
--   Let $|\Sigma|\ge2$, $\eta\ge0$, $K\ge0$, $M\ge1$, and let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t\in[T]}$, $T\ge1$, satisfy Items 1–3 of Definition 4.1 for the gadget: multipliers in $[1,M]$, only highest bidders win, and items are fully allocated. Then in every round:
--
--   1. every winner of the extra item pays at least $\eta K$, the bid of any other label autobidder;
--   2. every winner of a label item pays at least $\eta$.
--
--   Hence the average revenue satisfies
--
--   $$\frac1T\sum_{t=1}^T\mathrm{Revenue}(\boldsymbol m^{(t)})\ \ge\ \eta\,\bigl(K+|\Sigma|\bigr).$$
--
--   This bounds what the reduction behind Theorem 4.5 must pay for. Lemma 4.3 needs $\beta\le\eta M$ (footnote 12). So with $d$ gadgets, every sequence of the reduction has revenue at least $d\beta(K+|\Sigma|)/M$ from the gadgets alone, whatever the clause structure. For a fixed slack $\beta$ and a fixed revenue threshold, this term grows with the instance size.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, equation (5) and Table 1 (p. 12); proof of Lemma 4.3 (Section A.3, p. 32: 'the total payment in each round is at least K m^(t)'); footnote 12 and the parameter choice beta = eta M in the proof of Theorem 4.5 (p. 33)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Every sequence pays for the label assignment gadget** (arXiv:2602.09110v1, Table 1 / (5), p. 12,
and the proof of Lemma 4.3, p. 32: "the total payment in each round is at least `K m̄^{(t)}`").
In any round of an auction sequence of the label gadget with at least two labels, scale `η ≥ 0`,
`K ≥ 0` and `M ≥ 1`, every winner of the extra item pays at least `ηK` and every winner of a label
item pays at least `η`; hence the average revenue of every such sequence is at least
`η (K + |Σ|)`. -/
theorem label_gadget_forced_revenue {L : Type} [Fintype L] [Nontrivial L]
    (η M K : ℝ) (hη : 0 ≤ η) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (T : ℕ) (hT : 1 ≤ T) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsAuctionSeq T m x) :
    η * (K + Fintype.card L) ≤ (labelGadget L η M K).seqRevenue T m x := by
  sorry
end AutobidInapprox
