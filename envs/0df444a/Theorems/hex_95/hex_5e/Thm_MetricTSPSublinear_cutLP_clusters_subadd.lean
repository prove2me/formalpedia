-- Prove2me | Theorems.hex_95.hex_5e.Thm_MetricTSPSublinear_cutLP_clusters_subadd
-- name    : MetricTSPSublinear.cutLP_clusters_subadd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:38:34.578829+00:00
-- url     : https://prove2.me/theorems/955e94e1-27ce-5468-b527-ababe2974abc
-- title:
--   Gluing clusters: $K(S)\le\sum_\ell K(C_\ell)+\sum_\ell d(h_\ell,h_{\ell_0})$
-- statement:
--   An upper bound for the induced Cut LP value of a clustered terminal set, by gluing the clusters' local values with a star of connecting edges. It is the upper-bound counterpart of the cluster superadditivity theorem, and the LP form of merging local solutions in Azarmehr–Behnezhad (Section 6, Claim 6.1; Section 2.2.1). $K(S)$ is "the optimal value of the Cut LP on the metric induced by a vertex set $S$" (Section 4.2).
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$. A labelling $g:V\to\mathbb N$ splits $S$ into clusters $C_\ell=\{v\in S:g(v)=\ell\}$, $\ell\in g(S)$. Each cluster has a hub $h_\ell\in C_\ell$. Fix one label $\ell_0\in g(S)$.
--
--   **Claim.**
--   $$K(S)\;\le\;\sum_{\ell\in g(S)}K(C_\ell)\;+\;\sum_{\ell\in g(S)}d(h_\ell,h_{\ell_0}).$$
--
--   Together with `cutLP_clusters_superadd`, this sandwiches $K(S)$ between the sum of the local values plus $\lambda k/2$ and the sum of the local values plus the cost of a star connecting the hubs.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 6 (merging local solutions, Claim 6.1), Section 2.2.1, Section 4.2 K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_clusters_subadd {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (g : Fin n → ℕ) (h : ℕ → Fin n)
    (hh : ∀ l ∈ S.image g, h l ∈ S ∧ g (h l) = l) (l0 : ℕ) (hl0 : l0 ∈ S.image g) :
    cutLP d S ≤ ∑ l ∈ S.image g, cutLP d (S.filter (fun v => g v = l)) +
      ∑ l ∈ S.image g, d (h l) (h l0) := by sorry

end MetricTSPSublinear
