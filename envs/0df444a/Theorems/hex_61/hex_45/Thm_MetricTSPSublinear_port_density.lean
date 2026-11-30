-- Prove2me | Theorems.hex_61.hex_45.Thm_MetricTSPSublinear_port_density
-- name    : MetricTSPSublinear.port_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:36:13.384457+00:00
-- url     : https://prove2.me/theorems/61455637-db4c-4441-b601-0b5953a6fc7b
-- title:
--   Port density of the random cell decomposition: $\mathbb E\,\#(\text{ports}\cap J)\le 3|J|/\ell+3/G$
-- statement:
--   The port-density bound of the random cell decomposition in Azarmehr–Behnezhad: on a maximal degree-two path of the core, "the two possible buffer boundaries and the shifted grid give port density at most $3/\ell$" (proof of Claim 8.7).
--
--   Model a maximal degree-two path of the core as the interval $[0,\Lambda]$ and fix a scale $\ell>0$ and a resolution $G\ge 1$. A random decomposition picks a radius $R_i=\ell+i\ell/G$ and a shift $\theta_j=j\ell/G$, with $i,j\in\{0,\dots,G-1\}$ uniform and independent. Given $(R,\theta)$:
--
--   1. if $\Lambda-R\le R$, the whole path is buffer and carries no ports;
--   2. otherwise the ports are the two buffer boundaries $R$ and $\Lambda-R$, together with the grid points $R+\theta+k\ell$ ($k=0,1,2,\dots$) lying strictly between $R$ and $\Lambda-R$.
--
--   Then for every fixed interval $J=[a,b]\subseteq\mathbb R$ with $a\le b$, the expected number of ports in $J$ satisfies
--   $$\mathbb E\,\#(\text{ports}\cap J)\;=\;\frac1{G^2}\sum_{i,j<G}\#\big(\text{ports}(R_i,\theta_j)\cap J\big)\;\le\;\frac{3(b-a)}{\ell}+\frac3G .$$
--
--   This is the density estimate used repeatedly in Section 8 (Claims 8.4, 8.7 and 8.12) to bound how many cells a fixed piece of the core is cut into. The additive $3/G$ is the price of discretizing the continuous random radius and shift into $G$ values each, so that fair coins suffice.
--
--   **Formalization Note** The ports, radii and shifts are `MTSPCD.portCount`, `MTSPCD.radius` and `MTSPCD.shift` from the published definition module `MTSPR_MATH3`. The paper draws the radius and shift from continuous distributions, so its bound has no $3/G$ term.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 6 (random cell decomposition) and Section 8, proof of Claim 8.7, p.30 ("port density at most 3/l"); also proofs of Claims 8.4 and 8.12

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

namespace MetricTSPSublinear

theorem port_density {ℓ : ℝ} {G : ℕ} (hℓ : 0 < ℓ) (hG : 0 < G) (Λ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ i ∈ Finset.range G, ∑ j ∈ Finset.range G,
        (MTSPCD.portCount Λ ℓ (MTSPCD.radius ℓ G i) (MTSPCD.shift ℓ G j) a b : ℝ)) / (G : ℝ) ^ 2 ≤
      3 * (b - a) / ℓ + 3 / G := by sorry

end MetricTSPSublinear
