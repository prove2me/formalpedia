-- Prove2me | Theorems.hex_90.hex_cf.Thm_AutobidInapprox_label_gadget_forced_welfare
-- name    : AutobidInapprox.label_gadget_forced_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:18:40.15053+00:00
-- url     : https://prove2.me/theorems/90cf7bd8-3a2a-5f9f-aff6-44414070e25b
-- title:
--   Every second-price sequence obtains welfare at least $\eta(K+|\Sigma|)$ from a label assignment gadget
-- statement:
--   This is the welfare analogue of [label_gadget_forced_revenue](p2m:theorem/866ecd20-422d-518e-8373-ba7bff995b7b), for the label assignment gadget of equation (5) / Table 1 (p. 12), scaled by $\eta\ge0$. In that gadget every label autobidder values the extra item at $\eta K$, its own label item at $\eta M$, and the other label items at $\eta$.
--
--   Let $\eta\ge0$, $K\ge0$, $M\ge1$, and let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t\in[T]}$, $T\ge1$, satisfy Items 1–3 of Definition 4.1 for the gadget. Every unit of the extra item is worth at least $\eta K$ to whoever receives it, and every unit of a label item at least $\eta$. Since all items are fully allocated,
--
--   $$\frac1T\sum_{t=1}^T\mathrm{LWel}(\boldsymbol x^{(t)})\ \ge\ \eta\,\bigl(K+|\Sigma|\bigr).$$
--
--   In the proof of Theorem 4.9 the gadgets are scaled by $\eta$ with $\beta=\min\{\epsilon^2,\eta M\}$, so that their welfare $\eta\,d(|\Sigma|M+K)=\epsilon|\mathcal C|$ is negligible. This lemma shows that the gadget welfare is also *forced*. For a fixed slack $\beta\le\eta M$ (needed by Lemma 4.3), every sequence's welfare includes at least $d\beta(K+|\Sigma|)/M$ from the gadgets, in YES and NO instances alike.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, equation (5) and Table 1 (p. 12); proof of Theorem 4.9 (pp. 34-36), parameter choices eta = eps|C|/(d(|Sigma|M+K)) and beta = min{eps^2, eta M}

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Every sequence obtains welfare from the label assignment gadget** (arXiv:2602.09110v1, Table 1 /
(5), p. 12; proof of Theorem 4.9, pp. 34-36, where the gadgets are scaled by `η` with
`β = min{ε², ηM}`). In any auction sequence of the label gadget with scale `η ≥ 0`, `K ≥ 0` and
`M ≥ 1`, every unit of the extra item is worth at least `ηK` and every unit of a label item at least
`η` to whoever wins it; hence the average welfare of every such sequence is at least
`η (K + |Σ|)`. -/
theorem label_gadget_forced_welfare {L : Type} [Fintype L]
    (η M K : ℝ) (hη : 0 ≤ η) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (T : ℕ) (hT : 1 ≤ T) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsAuctionSeq T m x) :
    η * (K + Fintype.card L) ≤ (labelGadget L η M K).seqWelfare T x := by
  sorry
end AutobidInapprox
