-- Prove2me | Theorems.hex_b7.hex_08.Thm_FiniteEnergyPlane_exists_pos_dist_lt_of_dist_lt_of_isCompact
-- name    : FiniteEnergyPlane.exists_pos_dist_lt_of_dist_lt_of_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T17:08:42.36271+00:00
-- url     : https://prove2.me/theorems/b70801c8-abd6-55f0-8720-74fad6ad972e
-- title:
--   Points near the graph of a continuous function on a compact set
-- statement:
--   Let $X,Y$ be pseudometric spaces, $K\subseteq X$ compact and $f:X\to Y$ continuous on $K$. For every $\varepsilon>0$ there is $\delta>0$ such that, whenever $a,a'\in K$ satisfy $d(a,a')<\delta$ and $y\in Y$ satisfies $d(y,f(a'))<\delta$, then $d(y,f(a))<\varepsilon$.
--
--   Role: converts closeness to the graph of $f|_K$ (for instance in a Hausdorff or Vietoris sense) into pointwise closeness to $f$ on $K$.
--
--   **Formalization Note** Continuity is `ContinuousOn f K`, compactness is `IsCompact K`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.15 and Section 11

import Mathlib

namespace FiniteEnergyPlane

/-- Points near the graph of a continuous function on a compact set. Let `f` be continuous on a
compact set `K`. For every `ε > 0` there is `δ > 0` such that, whenever `a, a' ∈ K` satisfy
`dist a a' < δ` and `y` satisfies `dist y (f a') < δ`, then `dist y (f a) < ε`. -/
theorem exists_pos_dist_lt_of_dist_lt_of_isCompact {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ a' ∈ K, ∀ y : Y, dist a a' < δ → dist y (f a') < δ →
      dist y (f a) < ε := by
  sorry

end FiniteEnergyPlane
