-- Prove2me | Theorems.hex_cb.hex_bb.Thm_SpatialHalfspace_FullLabels_pi_avg_split
-- name    : SpatialHalfspace.FullLabels.pi_avg_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:16:10.772354+00:00
-- url     : https://prove2.me/theorems/cbbbc617-8f05-53b3-9070-1f297bdaa671
-- title:
--   Uniform bits and conditioning on the inside of a cut
-- statement:
--   This is the conditioning step used in the proofs of Theorem 4.3 and Lemma D.2 of the source: after revealing the inputs inside a cut, the bits outside remain independent and uniform.
--
--   Let $U$ be a finite set, and for each $u\in U$ and $b\in\{0,1\}$ let $\kappa_u(b)$ be a probability law on a measurable space. Draw $\sigma$ uniformly from $\{0,1\}^U$, then independent inputs $x_u\sim\kappa_u(\sigma_u)$, and an independent $R\sim\rho$ for a probability law $\rho$. The pair $(\sigma_u,x_u)$ has law
--   $$\lambda_u=\tfrac12\,\delta_0\otimes\kappa_u(0)+\tfrac12\,\delta_1\otimes\kappa_u(1),$$
--   and the pairs are independent across $u$. For every predicate $A$ on $U$ and every measurable $f\ge0$,
--   $$\frac1{2^{|U|}}\sum_{\sigma\in\{0,1\}^U}\mathbb E\bigl[f(\sigma,x,R)\mid\sigma\bigr]=\int\!\!\int f\bigl(\mathrm{merge}(s,y),R\bigr)\,d\Bigl(\textstyle\bigotimes_{u\notin A}\lambda_u\Bigr)(y)\;d\Bigl(\bigl(\textstyle\bigotimes_{u\in A}\lambda_u\bigr)\otimes\rho\Bigr)(s,R),$$
--   where $\mathrm{merge}(s,y)$ takes the pair of $u$ from $s$ if $A(u)$ holds and from $y$ otherwise.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, p. 11 (proof of Theorem 4.3: bits outside the ball stay uniform given S_t) and p. 20 (Lemma D.2)

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

/-- Averaging over uniform private bits and splitting a product law along a set of coordinates.
Let `U` be finite, `κ u b` probability laws, `σ` uniform on `{0,1}^U` and, given `σ`, inputs
`x_u ∼ κ u σ_u` independently, together with an independent `R ∼ ρ`. Writing
`λ_u = ½ δ_0 ⊗ κ u 0 + ½ δ_1 ⊗ κ u 1` for the law of the pair `(σ_u, x_u)`, for every measurable
`f ≥ 0` and every predicate `A` on `U`,
`2^{-|U|} ∑_σ E[f(σ, x, R) | σ] = ∫ ∫ f(merge(s, y), R) dλ_{Aᶜ}(y) d(λ_A ⊗ ρ)(s, R)`,
where the pairs on `A` (and `R`) are integrated outside and the pairs off `A` inside. -/
theorem pi_avg_split {U : Type} [Fintype U] [DecidableEq U] {Inp Tp : Type} [MeasurableSpace Inp]
    [MeasurableSpace Tp] (κ : U → Bool → Measure Inp) (hκ : ∀ u b, IsProbabilityMeasure (κ u b))
    (ρ : Measure Tp) [IsProbabilityMeasure ρ] (A : U → Prop) [DecidablePred A]
    (f : ((U → Bool) × (U → Inp)) × Tp → ℝ≥0∞) (hf : Measurable f) :
    (Fintype.card (U → Bool) : ℝ≥0∞)⁻¹ * ∑ σ : U → Bool,
        ∫⁻ xR, f ((σ, xR.1), xR.2) ∂((Measure.pi fun u => κ u (σ u)).prod ρ) =
      ∫⁻ s, ∫⁻ y, f ((fun u => if h : A u then (s.1 ⟨u, h⟩).1 else (y ⟨u, h⟩).1,
            fun u => if h : A u then (s.1 ⟨u, h⟩).2 else (y ⟨u, h⟩).2), s.2)
          ∂(Measure.pi fun u : {u // ¬ A u} =>
            (2⁻¹ : ℝ≥0∞) • ((κ u false).map (Prod.mk false) + (κ u true).map (Prod.mk true)))
        ∂((Measure.pi fun u : {u // A u} =>
            (2⁻¹ : ℝ≥0∞) • ((κ u false).map (Prod.mk false) + (κ u true).map (Prod.mk true))).prod ρ) := by
  sorry

end SpatialHalfspace.FullLabels
