-- Prove2me | Theorems.hex_a9.hex_e2.Thm_CarbonPricingTraffic_lemma_5_2_segment_potential
-- name    : CarbonPricingTraffic.lemma_5_2_segment_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:19:55.088822+00:00
-- url     : https://prove2.me/theorems/a9e20646-c10b-5d24-8cb5-70419f390eae
-- title:
--   Lemma 5.2 (proof): $q_{e,k}(y)=\frac{a_{e,k}}2y^2+c_e(\sigma_{e,k})y$ and $q_{e,k}'(y)=c_e(\sigma_{e,k}+y)$
-- statement:
--   Let $c:\mathbb R\to\mathbb R$ be an edge cost function that is affine with slope $a$ on the segment $[\sigma,\sigma+u]$:
--   $$
--   c(\sigma+t)=a\,t+c(\sigma)\qquad(0\le t\le u).
--   $$
--   Then for every $0\le y\le u$ the segment potential satisfies
--   $$
--   q(y):=\int_0^y c(\sigma+t)\,dt=\frac a2\,y^2+c(\sigma)\,y ,
--   $$
--   and its derivative is the marginal cost of the segment,
--   $$
--   q'(y)=c(\sigma)+a\,y=c(\sigma+y).
--   $$
--
--   In the proof of Lemma 5.2, with $\sigma=\sigma_{e,k}$, $u=u_{e,k}$ and $a=a_{e,k}$, this is the formula $q^\lambda_{e,k}(y)=\frac{a_{e,k}}2y^2+c^\lambda_e(\sigma_{e,k})\,y$ for the quadratic objective of (QP$_\lambda$). The derivative identity $(q^\lambda_{e,k})'(y_{e,k})=c^\lambda_e(\sigma_{e,k}+y_{e,k})$ is used in the exchange argument behind (11).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, p. 28 (definition of q^λ_{e,k} and the derivative identity before (11))

import Mathlib

namespace CarbonPricingTraffic

/-- **The segment potentials `q^λ_{e,k}` in the proof of Lemma 5.2** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 28). If the edge cost
is affine with slope `a` on the segment `[σ, σ + u]`, i.e. `c(σ + t) = a t + c(σ)` for `0 ≤ t ≤ u`,
then for `0 ≤ y ≤ u`
`q(y) = ∫₀^y c(σ + t) dt = (a/2) y² + c(σ) y`,
and the marginal cost of the segment is `q'(y) = c(σ) + a y = c(σ + y)`. -/
theorem lemma_5_2_segment_potential (c : ℝ → ℝ) (σ u a : ℝ)
    (haff : ∀ t ∈ Set.Icc 0 u, c (σ + t) = a * t + c σ) (y : ℝ) (hy0 : 0 ≤ y) (hyu : y ≤ u) :
    ∫ t in (0 : ℝ)..y, c (σ + t) = a / 2 * y ^ 2 + c σ * y ∧
    HasDerivAt (fun z => a / 2 * z ^ 2 + c σ * z) (c σ + a * y) y ∧
    c σ + a * y = c (σ + y) := by sorry

end CarbonPricingTraffic
