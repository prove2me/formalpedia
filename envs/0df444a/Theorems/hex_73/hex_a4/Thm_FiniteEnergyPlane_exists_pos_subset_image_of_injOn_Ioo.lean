-- Prove2me | Theorems.hex_73.hex_a4.Thm_FiniteEnergyPlane_exists_pos_subset_image_of_injOn_Ioo
-- name    : FiniteEnergyPlane.exists_pos_subset_image_of_injOn_Ioo
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:38:21.896545+00:00
-- url     : https://prove2.me/theorems/73a46ca2-9621-5129-9ed2-8040fc57f244
-- title:
--   A continuous injective function on (-a, a) takes all values near f(0)
-- statement:
--   Let $a>0$ and let $f:\mathbb{R}\to\mathbb{R}$ be continuous and injective on $(-a,a)$. Then there is $\eta>0$ such that every $y$ with $|y-f(0)|<\eta$ equals $f(\tau)$ for some $\tau\in(-a,a)$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.eventually_image_eq_of_holoDisk_family`; the image of an interval under such an $f$ is a neighbourhood of $f(0)$.
--
--   **Formalization Note** Continuity and injectivity are `ContinuousOn f (Set.Ioo (-a) a)` and `Set.InjOn f (Set.Ioo (-a) a)`; only the values of $f$ on $(-a,a)$ matter.
-- source:
--   Elementary real analysis

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Field.Basic

namespace FiniteEnergyPlane

/-- A real function that is continuous and injective on `(-a, a)` takes every value close enough to `f 0`
somewhere in `(-a, a)`. -/
theorem exists_pos_subset_image_of_injOn_Ioo (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Ioo (-a) a)) (hi : Set.InjOn f (Set.Ioo (-a) a)) :
    ∃ η > 0, ∀ y : ℝ, |y - f 0| < η → ∃ τ ∈ Set.Ioo (-a) a, f τ = y := by
  sorry

end FiniteEnergyPlane
