-- Prove2me | Theorems.hex_5b.hex_c9.Thm_MetricTSPSublinear_cutLP_clusters_superadd
-- name    : MetricTSPSublinear.cutLP_clusters_superadd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:24:53.607109+00:00
-- url     : https://prove2.me/theorems/5bc98fd9-3af2-5e97-8ff3-55b1ba6dd95b
-- title:
--   Separated clusters: $\sum_\ell K(C_\ell)+\lambda k/2\le K(S)$
-- statement:
--   Superadditivity of the induced Cut LP value over many well-separated clusters. It is the LP form of the paper's principle that local LP values on far-apart parts add up to a lower bound on the global value (Azarmehr–Behnezhad, Section 6, local solutions and Claim 6.1). $K(S)$ is "the optimal value of the Cut LP on the metric induced by a vertex set $S$" (Section 4.2).
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$. A labelling $g:V\to\mathbb N$ splits $S$ into clusters $C_\ell=\{v\in S:g(v)=\ell\}$, $\ell\in g(S)$, and there are $k=|g(S)|\ge2$ of them. Let $\delta_\ell$ bound the diameter of $C_\ell$, and let $\lambda\ge0$, such that:
--
--   1. $d(a,b)\le\delta_\ell$ for $a,b\in C_\ell$;
--   2. $d(a,b)\ge\delta_{g(a)}+\delta_{g(b)}+\lambda$ whenever $a,b\in S$ lie in different clusters.
--
--   **Claim.**
--   $$\sum_{\ell\in g(S)}K(C_\ell)\;+\;\frac{\lambda\,k}{2}\;\le\;K(S).$$
--
--   Special cases:
--
--   - Taking $k=2$ recovers the two-part bound `cutLP_separated_superadd`.
--   - Dropping the $K(C_\ell)\ge0$ terms and taking $\delta\equiv0$ gives the moat bound $k\lambda\le2K(S)$ (`cutLP_cluster_lb`).
--
--   The claim says that the Cut LP pays for each cluster's internal structure and, in addition, $\lambda/2$ per cluster for connecting it.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 6 (local solutions on separated cells, Claim 6.1), Section 2.1.1 Cut LP (P), Section 4.2 K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_clusters_superadd {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (g : Fin n → ℕ) (hL : 2 ≤ (S.image g).card) (δ : ℕ → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, g a = g b → d a b ≤ δ (g a))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, g a ≠ g b → δ (g a) + δ (g b) + lam ≤ d a b) :
    ∑ l ∈ S.image g, cutLP d (S.filter (fun v => g v = l)) + lam * (S.image g).card / 2 ≤
      cutLP d S := by sorry

end MetricTSPSublinear
