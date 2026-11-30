-- Prove2me | Theorems.hex_6f.hex_8d.Thm_FiniteEnergyPlane_exists_pos_forall_dist_lt_of_injOn_of_isCompact
-- name    : FiniteEnergyPlane.exists_pos_forall_dist_lt_of_injOn_of_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T10:36:55.686113+00:00
-- url     : https://prove2.me/theorems/6f8d60a6-16c8-4800-904e-32ce6c08600c
-- title:
--   Continuity of the inverse of an injective continuous map on a compact set
-- statement:
--   Let $X$, $Y$ be metric spaces, $K \subseteq X$ compact, and $f : X \to Y$ continuous and injective on $K$. For every $x_0 \in K$ and $\varepsilon > 0$ there is $\delta > 0$ such that every $x \in K$ with $d(f(x), f(x_0)) < \delta$ satisfies $d(x, x_0) < \varepsilon$.
--
--   **Role.** The inverse of an injective continuous map on a compact set is continuous; stated pointwise, in the form used to localize points of an embedded compact set (for example the image of a closed disk or a circle) near a given image point.
-- source:
--   Standard calculus/topology lemma; used in the setting of H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), Theorem 4.4

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A map that is continuous and injective on a compact set `K` has a continuous inverse on its
image at every point: if `f x` is close to `f x₀` (with `x, x₀ ∈ K`), then `x` is close to `x₀`. -/
theorem exists_pos_forall_dist_lt_of_injOn_of_isCompact {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hinj : Set.InjOn f K) (x₀ : X) (hx₀ : x₀ ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, dist (f x) (f x₀) < δ → dist x x₀ < ε := by
  sorry

end FiniteEnergyPlane
