-- Prove2me | Theorems.hex_d7.hex_b3.Thm_MetricTSPSublinear_cutLP_net_transfer
-- name    : MetricTSPSublinear.cutLP_net_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:32:15.612801+00:00
-- url     : https://prove2.me/theorems/d7b3a139-a619-52d9-824e-c51decb615a6
-- title:
--   Terminal transfer: $|K(S)-K(T)|\le\max(\sum_{S}d(v,T),\sum_{T}d(w,S))$
-- statement:
--   Stability of the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad under moving terminals. The paper repeatedly replaces a terminal set by a nearby one (a net or a refinement; Sections 2.2.1 and 4.2) and charges the change in $K$ to distances. Here $K(S)$ is "the optimal value of the Cut LP on the metric induced by a vertex set $S$" (Section 4.2).
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$, and $S,T\subseteq V$. Let $f$ map each $v\in S$ to a point $f(v)\in T$, and $g$ map each $w\in T$ to a point $g(w)\in S$; for example, nearest points.
--
--   **Claim.**
--   $$\big|K(S)-K(T)\big|\;\le\;\max\Big(\sum_{v\in S}d(v,f(v)),\ \sum_{w\in T}d(w,g(w))\Big).$$
--
--   In particular, one direction alone gives $K(S)\le K(T)+\sum_{v\in S}d(v,T)$: the Cut LP value of a terminal set is controlled by that of any net plus the total distance of the terminals to the net.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1 terminal refinement and nets; Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_net_transfer {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S T : Finset (Fin n)) (f g : Fin n → Fin n) (hf : ∀ v ∈ S, f v ∈ T) (hg : ∀ w ∈ T, g w ∈ S) :
    |cutLP d S - cutLP d T| ≤ max (∑ v ∈ S, d v (f v)) (∑ w ∈ T, d w (g w)) := by sorry

end MetricTSPSublinear
