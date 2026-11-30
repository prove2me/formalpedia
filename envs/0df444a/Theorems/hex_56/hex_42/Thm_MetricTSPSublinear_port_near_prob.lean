-- Prove2me | Theorems.hex_56.hex_42.Thm_MetricTSPSublinear_port_near_prob
-- name    : MetricTSPSublinear.port_near_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:40:20.257235+00:00
-- url     : https://prove2.me/theorems/5642f23c-73b4-4bfe-9e71-04554e5efbb8
-- title:
--   A point is within $\rho$ of a port with probability $\le 6\rho/\ell+3/G$
-- statement:
--   A point is near a port with probability $O(\rho/\ell)$, the estimate behind "a vertex ... is guarded with probability $O(r/\ell)$" in the proofs of **Claims 8.4 and 8.12** of Azarmehr–Behnezhad.
--
--   Use the random cell decomposition of a maximal degree-two path $[0,\Lambda]$ of the core, with scale $\ell>0$ and resolution $G\ge1$. The radius $R_i=\ell+i\ell/G$ and the shift $\theta_j=j\ell/G$ are drawn with $i,j\in\{0,\dots,G-1\}$ uniform and independent. If $R<\Lambda-R$, the ports are $R$, $\Lambda-R$ and the grid points $R+\theta+k\ell$ strictly between them; otherwise there are none.
--
--   For every point $x\in\mathbb R$ and every radius $\rho\ge0$,
--   $$\Pr_{i,j}\big[\exists\ \text{port } y \text{ of } (R_i,\theta_j) \text{ with } |y-x|\le\rho\big]\;\le\;\frac{6\rho}{\ell}+\frac3G .$$
--
--   In the paper, a vertex can be guarded only if its image on the core lies within distance $O(r)$ of a port. This bound therefore shows that the expected loss from guarded vertices is $O(nr^2/\ell)=o(M)$.
--
--   **Formalization Note** The ports, radii and shifts are those of the published definition module `MTSPR_MATH3` (`MTSPCD.ports`, `MTSPCD.radius`, `MTSPCD.shift`). The probability is the fraction of the $G^2$ index pairs. The extra $3/G$ comes from discretizing the paper's continuous radius and shift.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8, proofs of Claim 8.4 (p.27) and Claim 8.12 (p.31): a vertex is guarded with probability O(r/l)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

namespace MetricTSPSublinear

theorem port_near_prob {ℓ : ℝ} {G : ℕ} (hℓ : 0 < ℓ) (hG : 0 < G) (Λ x : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((((Finset.range G ×ˢ Finset.range G).filter (fun p : ℕ × ℕ =>
        ∃ y ∈ MTSPCD.ports Λ ℓ (MTSPCD.radius ℓ G p.1) (MTSPCD.shift ℓ G p.2), |y - x| ≤ ρ)).card : ℝ)) /
        (G : ℝ) ^ 2 ≤ 6 * ρ / ℓ + 3 / G := by sorry

end MetricTSPSublinear
