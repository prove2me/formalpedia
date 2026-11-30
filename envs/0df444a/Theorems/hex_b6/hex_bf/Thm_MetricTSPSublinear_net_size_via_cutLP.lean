-- Prove2me | Theorems.hex_b6.hex_bf.Thm_MetricTSPSublinear_net_size_via_cutLP
-- name    : MetricTSPSublinear.net_size_via_cutLP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:58:50.794682+00:00
-- url     : https://prove2.me/theorems/b6bf876c-366d-5ddf-bd1a-5d677e07e344
-- title:
--   Sec 2.2.1: $r$-separated $N$ has $|N|\,r\le2K(N)\le2M$
-- statement:
--   The size bound for $r$-nets in **Section 2.2.1 (The Computed Core)** of Azarmehr–Behnezhad, obtained through the Cut LP: "Since there exists a Hamiltonian cycle of length at most $2M$, any $r$-net $N$ satisfies $|N|\le O(M/r)$."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$, with MST weight $M$.
--   2. $N\subseteq V$ has $|N|\ge2$, $r\ge0$, and $N$ is $r$-separated: $d(u,v)>r$ for all distinct $u,v\in N$ (the packing property of an $r$-net).
--
--   **Claim.**
--   $$|N|\cdot r\le2K(N)\qquad\text{and}\qquad K(N)\le M .$$
--
--   In particular $|N|\le2M/r$ for $r>0$, which is the bound $|N|=O(M/r)$ used for $r$-nets. This proof goes through the Cut LP: an $r$-separated set has Cut LP value at least $|N|r/2$, and Cut LP values never exceed $M$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1 (The Computed Core), 'any r-net N satisfies |N| <= O(M/r)' (p.5); alternative proof via the Cut LP

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem net_size_via_cutLP {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (N : Finset (Fin n)) (hN : 2 ≤ N.card) (r : ℝ) (hr : 0 ≤ r)
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → r < d u v) :
    (N.card : ℝ) * r ≤ 2 * cutLP d N ∧ cutLP d N ≤ DoublingMST.mstWeight d := by sorry

end MetricTSPSublinear
