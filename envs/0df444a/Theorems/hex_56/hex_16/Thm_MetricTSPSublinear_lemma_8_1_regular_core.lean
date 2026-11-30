-- Prove2me | Theorems.hex_56.hex_16.Thm_MetricTSPSublinear_lemma_8_1_regular_core
-- name    : MetricTSPSublinear.lemma_8_1_regular_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:51:31.877455+00:00
-- url     : https://prove2.me/theorems/56164960-e610-4b3a-a540-b3f5820e2c74
-- title:
--   Lemma 8.1: regular cells keep core length $K(S)-w(B)-2M/Q-o(M)$
-- statement:
--   The core-length step in the proof of **Lemma 8.1** of Azarmehr–Behnezhad: "The aligned core has weight $K(S)-w(B)$, and Claim 8.15 bounds the part omitted by contracted cells. Therefore,
--   $$\sum_{P\text{ regular}}\bigl(w(P)-w(B\cap P)\bigr)\ge K(S)-w(B)-\frac{2M}{Q}-o(M)."$$
--
--   **Setting.**
--
--   1. The cells of the decomposition form a finite set, partitioned into regular cells and contracted cells.
--   2. Each cell $P$ has core length $w(P)$ and aligned-away length $w(B\cap P)\ge0$.
--   3. (Lemma 5.5) Summing over all cells, the aligned core has weight
--   $$\sum_P\bigl(w(P)-w(B\cap P)\bigr)=K(S)-w(B).$$
--   4. (Claim 8.15) The contracted cells have total core length $\sum_{P\text{ contracted}}w(P)\le E_{\mathrm{core}}$, where in the paper $E_{\mathrm{core}}=\frac{2M}{Q}+o(M)$.
--
--   **Claim.**
--   $$\sum_{P\text{ regular}}\bigl(w(P)-w(B\cap P)\bigr)\ \ge\ K(S)-w(B)-E_{\mathrm{core}} .$$
--
--   Adding this to Lemmas 8.3 and 8.11 and accounting for hanging weight with Claim 8.2 gives the first bound of Lemma 8.1.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, after Claim 8.15 (p.33)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_8_1_regular_core {κ : Type} [DecidableEq κ] (Cells Reg Con : Finset κ) (w wB : κ → ℝ) (KS WB Ecore : ℝ)
    (hpart : Reg ∪ Con = Cells) (hdisj : Disjoint Reg Con)
    (hB : ∀ P, 0 ≤ wB P)
    (hcore : ∑ P ∈ Cells, (w P - wB P) = KS - WB)
    (hcon : ∑ P ∈ Con, w P ≤ Ecore) :
    KS - WB - Ecore ≤ ∑ P ∈ Reg, (w P - wB P) := by sorry

end MetricTSPSublinear
