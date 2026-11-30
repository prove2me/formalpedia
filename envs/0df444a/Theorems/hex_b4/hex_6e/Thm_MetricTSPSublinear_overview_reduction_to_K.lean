-- Prove2me | Theorems.hex_b4.hex_6e.Thm_MetricTSPSublinear_overview_reduction_to_K
-- name    : MetricTSPSublinear.overview_reduction_to_K
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:25:27.928528+00:00
-- url     : https://prove2.me/theorems/b46ed5ba-3895-56e5-9047-12dff237b7ab
-- title:
--   Overview: $\mathrm{TSP}\approx 2M\Rightarrow K\approx M$ and $\mathrm{TSP}\approx M\Rightarrow K\approx M/2$
-- statement:
--   The reduction of TSP approximation to Cut-LP approximation in the overview of Azarmehr–Behnezhad (Section 2.1.1): "To beat 2-approximation for TSP all we need to do is distinguish $\mathrm{TSP}\approx 2M$ from $\mathrm{TSP}\approx M$. In the former case, (1) and (2) imply $K\approx M$ and in the latter we must have $K\approx M/2$. Hence, distinguishing $K\approx M$ from $K\approx M/2$ suffices for our purpose."
--
--   **Setting.** $d$ is a metric on $\{0,\dots,n-1\}$, $M$ is its MST weight, $K$ the value of the Cut LP (P), and $\mathrm{TSP}$ the optimal tour length. Let $\eta\in\mathbb R$ be a slack parameter.
--
--   **Claim.**
--
--   1. If $\mathrm{TSP}\ge(2-\eta)M$, then $K\ge(1-\eta)M$.
--   2. If $\mathrm{TSP}\le(1+\eta)M$, then $K\le\frac{1+\eta}{2}M$.
--   3. Conversely, if $K\ge(1-\eta)M$, then $\mathrm{TSP}\ge(2-2\eta)M$.
--   4. If $K\le\frac{1+\eta}{2}M$, then $\mathrm{TSP}\le\frac{3+\eta}{2}M$.
--
--   Items 1–2 are the two implications quoted above, with explicit slack. Items 3–4 show that the converse holds up to constant factors. So deciding between $K\approx M$ and $K\approx M/2$ separates tours of length about $2M$ from tours of length at most about $\tfrac32M$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1, discussion after inequalities (1)-(2) (p.3)

import Mathlib
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem overview_reduction_to_K {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) (η : ℝ) :
    ((2 - η) * DoublingMST.mstWeight d ≤ MetricTSP.tspOpt d →
        (1 - η) * DoublingMST.mstWeight d ≤ cutLP d Finset.univ) ∧
    (MetricTSP.tspOpt d ≤ (1 + η) * DoublingMST.mstWeight d →
        cutLP d Finset.univ ≤ (1 + η) / 2 * DoublingMST.mstWeight d) ∧
    ((1 - η) * DoublingMST.mstWeight d ≤ cutLP d Finset.univ →
        (2 - 2 * η) * DoublingMST.mstWeight d ≤ MetricTSP.tspOpt d) ∧
    (cutLP d Finset.univ ≤ (1 + η) / 2 * DoublingMST.mstWeight d →
        MetricTSP.tspOpt d ≤ (3 + η) / 2 * DoublingMST.mstWeight d) := by sorry

end MetricTSPSublinear
