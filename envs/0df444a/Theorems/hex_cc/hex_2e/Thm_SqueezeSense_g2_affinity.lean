-- Prove2me | Theorems.hex_cc.hex_2e.Thm_SqueezeSense_g2_affinity
-- name    : SqueezeSense.g2_affinity
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-11T22:56:12.639679+00:00
-- url     : https://prove2.me/theorems/cc2efd20-4560-5900-a5fb-1bb3309e5ae7
-- title:
--   Affinity of two isotropic Gaussian densities: $\int\sqrt{g_\mu g_\nu}=\exp(-\|\mu-\nu\|^2/8v)$
-- statement:
--   Let $g_\mu$ be the isotropic Gaussian density on $\mathbb{R}^2$ with mean $\mu$ and variance $v>0$ (the density of $\mathcal N(\mu, v\,\mathrm{id})$). Then the Bhattacharyya affinity of two such densities with the *same* variance is
--
--   $$\int_{\mathbb{R}^2}\sqrt{g_\mu(y)\,g_\nu(y)}\;dy \;=\; \exp\!\Bigl(-\frac{\|\mu-\nu\|^2}{8v}\Bigr).$$
--
--   This one computation is the quantitative heart of the paper's Appendix-H analysis of the simplified access model: the local outcome law of a unit-time node is exactly $g_{\mu}$ with $\mu$ the rotated displacement $\mu=(a\cdot\xi, b\cdot\xi)$, so the affinity controls, block by block, how much a transcript can distinguish two coefficient sequences. It is the input to the per-node Chernoff-type estimates (lemmas 37 and 47 of the source) and hence to the multi-block lower bounds (lemmas 38 and 48) used in the two sensing-time lower bounds of Theorem 1.
--
--   The proof is the standard completion of the square: $\sqrt{g_\mu g_\nu} = (2\pi v)^{-1}\exp(-\|\mu-\nu\|^2/8v)\exp(-\frac{1}{2v}\|y-m\|^2)$ with $m=(\mu+\nu)/2$, followed by the normalisation of the Gaussian density.
-- source:
--   arXiv:2609.38678v1, Appendix H (the per-block affinity computation behind Lemmas 37, 38, 47, 48)

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense

/-- The Bhattacharyya affinity of two isotropic Gaussian densities with the same variance `v`:
`∫ y, sqrt (g2 μ₁ v y * g2 μ₂ v y) = exp (-(‖μ₁ - μ₂‖^2) / (8 * v))`. -/
theorem g2_affinity {v : ℝ} (hv : 0 < v) (μ₁ μ₂ : E2) :
    ∫ y : E2, Real.sqrt (g2 μ₁ v y * g2 μ₂ v y) =
      Real.exp (-(‖μ₁ - μ₂‖ ^ 2) / (8 * v)) := by sorry

end SqueezeSense
