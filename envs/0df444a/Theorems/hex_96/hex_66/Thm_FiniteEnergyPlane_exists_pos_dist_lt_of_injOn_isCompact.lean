-- Prove2me | Theorems.hex_96.hex_66.Thm_FiniteEnergyPlane_exists_pos_dist_lt_of_injOn_isCompact
-- name    : FiniteEnergyPlane.exists_pos_dist_lt_of_injOn_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:09:12.430104+00:00
-- url     : https://prove2.me/theorems/9666929e-4666-583e-95ae-1c53847f4b1a
-- title:
--   A continuous map injective on a compact set has a uniform inverse modulus there
-- statement:
--   Let $X$ and $Y$ be metric spaces, $K\subset X$ compact, and $f:X\to Y$ continuous on $K$ and injective on $K$. Then $f$ has a uniform inverse modulus on $K$: for every $\delta>0$ there is $\eta>0$ such that
--   $$x,y\in K,\quad d\big(f(x),f(y)\big)<\eta\ \Longrightarrow\ d(x,y)<\delta .$$
--
--   Role: turns closeness of images under an embedding of a compact set into closeness of the preimages, uniformly; used to control boundary loops $c$ with $e\circ c$ close to $e\circ c_0$ for an embedded disk $e$.
--
--   **Formalization Note** Continuity is `ContinuousOn f K`, injectivity `Set.InjOn f K`, compactness `IsCompact K`; distances are `dist`.
-- source:
--   Standard

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

namespace FiniteEnergyPlane

open Metric

/-- A map that is continuous and injective on a compact set `K` has a uniform inverse modulus there:
for every `δ > 0` there is `η > 0` such that points of `K` whose images are `η`-close are `δ`-close. -/
theorem exists_pos_dist_lt_of_injOn_isCompact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) < η → dist x y < δ := by
  sorry

end FiniteEnergyPlane
