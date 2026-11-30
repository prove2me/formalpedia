-- Prove2me | Theorems.hex_57.hex_49.Thm_MetricTSPSublinear_cutLP_triangle
-- name    : MetricTSPSublinear.cutLP_triangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:33.649765+00:00
-- url     : https://prove2.me/theorems/574920d3-fa0b-512b-95b9-24866efc355c
-- title:
--   Cut LP on three points: $K(\{a,b,c\})=\tfrac12(d_{ab}+d_{bc}+d_{ca})$
-- statement:
--   An exact evaluation of the Cut LP (P) of Azarmehr–Behnezhad (Section 2.1.1) on three points, in the spirit of the overview's worked examples (Figure 2.1). It uses the induced values of Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$".
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$, and $a,b,c\in V$ are pairwise distinct.
--
--   **Claim.**
--   $$K(\{a,b,c\})=\frac{d(a,b)+d(b,c)+d(c,a)}{2}.$$
--
--   So on three points the Cut LP equals half the perimeter of the triangle, which is half the length of the unique Hamiltonian cycle. This matches the identity "Held–Karp $=2K$" with the optimal tour. Together with the two-point value $K(\{u,v\})=d(u,v)$ (platform theorem `MetricTSPSublinear.cutLP_pair_diam`), it determines $K$ on all sets of at most three points.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) and worked examples (Figure 2.1, pp.2-4); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_triangle {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cutLP d {a, b, c} = (d a b + d b c + d c a) / 2 := by sorry

end MetricTSPSublinear
