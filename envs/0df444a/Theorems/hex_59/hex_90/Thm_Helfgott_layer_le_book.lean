-- Prove2me | Theorems.hex_59.hex_90.Thm_Helfgott_layer_le_book
-- name    : Helfgott.layer_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T10:02:48.259509+00:00
-- url     : https://prove2.me/theorems/59902c0a-95b4-5d79-94fc-1ac4c244c729
-- title:
--   Layer decomposition of a weighted integral
-- statement:
--   ## Layer decomposition of a weighted integral
--
--   For a non-decreasing family of measurable sets $M(n)$, a non-negative integrable $u$ and a
--   weight $v$ bounded by $g(n)$ off $M(n)$,
--   $$\int_{M(r_0)^c}uv\le\sum_{r_0\le n<k}g(n)\bigl(\int_{M(n+1)}u-\int_{M(n)}u\bigr)
--   +\int_{M(k)^c}uv.$$
--   This is `layer_le` of calr3/ternary-goldbach `MinorArcs/Prop1312.lean`, proved by induction
--   using `setIntegral_union`. One layer of the integral chain.
-- source:
--   calr3/ternary-goldbach MinorArcs/Prop1312.lean: layer_le.

import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem layer_le_book {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u v : Ω → ℝ} (hu : Integrable u μ) (huv : Integrable (fun ω => u ω * v ω) μ)
    (hu0 : ∀ ω, 0 ≤ u ω) {M : ℕ → Set Ω} (hM : ∀ n, MeasurableSet (M n))
    (hmono : Monotone M)
    {g : ℕ → ℝ} {r₀ K : ℕ} (hv : ∀ n, r₀ ≤ n → n < K → ∀ ω ∉ M n, v ω ≤ g n) :
    ∀ k, r₀ ≤ k → k ≤ K → ∫ ω in (M r₀)ᶜ, u ω * v ω ∂μ ≤
      ∑ n ∈ Finset.Ico r₀ k, g n * ((∫ ω in M (n + 1), u ω ∂μ) - ∫ ω in M n, u ω ∂μ) +
        ∫ ω in (M k)ᶜ, u ω * v ω ∂μ := by sorry

end Helfgott
