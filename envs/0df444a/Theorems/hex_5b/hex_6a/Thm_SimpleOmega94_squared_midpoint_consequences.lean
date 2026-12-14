-- Prove2me | Theorems.hex_5b.hex_6a.Thm_SimpleOmega94_squared_midpoint_consequences
-- name    : SimpleOmega94.squared_midpoint_consequences
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:02:06.524093+00:00
-- url     : https://prove2.me/theorems/5b6a9d7b-faa6-54b0-a514-f2955e83911e
-- title:
--   Consequences of the squared-midpoint inequality (Corollary 3.6)
-- statement:
--   Let $(X, d)$ be a complete metric space equipped with segments $[x, y]_s$ ($s \in [0, 1]$) satisfying the squared-midpoint inequality
--   $$d\bigl(z, [x, y]_{1/2}\bigr)^2 \le \frac{1}{2} d(z, x)^2 + \frac{1}{2} d(z, y)^2 - \frac{1}{4} d(x, y)^2 \qquad (x, y, z \in X).$$
--   Then the following structural consequences hold:
--
--   1. **Strong convexity and geodesic uniqueness:** For all $x, y, z \in X$ and $s \in [0, 1]$,
--      $$d(z, [x, y]_s)^2 \le (1 - s) d(z, x)^2 + s d(z, y)^2 - s(1 - s) d(x, y)^2,$$
--      geodesic segments are unique, reverse symmetrically ($[x, y]_s = [y, x]_{1-s}$), have constant speed $d([x, y]_a, [x, y]_b) = |b - a| d(x, y)$, reparametrize on subsegments, depend continuously on $s \in [0, 1]$, satisfy Busemann convexity $d([x, y]_s, [x', y']_s) \le (1 - s) d(x, x') + s d(y, y')$, and closed midpoint-closed subsets are segment-convex.
--   2. **Unique minimizers and variance inequality:** Every continuous nonnegative $\alpha$-strongly convex function $V$ ($\alpha > 0$) on a nonempty closed segment-convex subset $C \subseteq X$ admits a unique minimizer $b \in C$ satisfying $V(b) + \alpha d(z, b)^2 \le V(z)$ for all $z \in C$. In particular, finite barycenters, circumcenters of nonempty bounded sets, and nearest-point projections exist uniquely with quadratic variance bounds.
--   3. **Directional pairing:** For all $o, x, y \in X$, the function $s \mapsto d(x, [o, y]_s)^2 - s^2 d(o, y)^2$ is convex on $[0, 1]$, so its difference quotient decreases monotonically as $s \downarrow 0$ to the directional pairing $\langle x, y \rangle_o$, obeying $\frac{1}{2}(d(o, x)^2 + d(o, y)^2 - d(x, y)^2) \le \langle x, y \rangle_o \le d(o, x) d(o, y)$, $\langle x, x \rangle_o = d(o, x)^2$, and $d(o, x)^2 - 2\rho \langle x, y \rangle_o + \rho^2 d(o, y)^2 \le d(x, [o, y]_\rho)^2$ for all $\rho \in [0, 1]$.
--   4. **Stability under products and ultralimits:** Finite weighted $\ell_2$-products and pointed ultralimits of squared-midpoint spaces are again squared-midpoint spaces with coordinatewise segments and commuting finite barycenters.
--
--   This result supplies the metric-geometric toolkit (unique barycenters, circumcenters, projections, directional pairings, and ultralimit stability) used in the freezing, Cauchy-pairing, and contractive incidence-averaging steps of the lower bound $\omega_F \ge 9/4$.
--
--   **Formalization Note:** Formalized over the `SimpleOmega94.SquaredMidpointSpace` and `SimpleOmega94.dirPairing` definitions in `Definitions.Def_SimpleOmega94_SpectralSpace`.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false

open Filter Topology BigOperators

namespace SimpleOmega94

/-- **Consequences of the squared-midpoint inequality (Corollary 3.6):**
In every `SquaredMidpointSpace`:
(1) Strong convexity for all `s ∈ [0, 1]`, geodesic uniqueness, endpoints, symmetry,
    constant-speed distance along segments, subsegment reparametrization, continuity on `[0, 1]`,
    Busemann convexity, and closed midpoint-closed sets being `seg`-convex;
(2) Unique minimizer and variance inequality for strongly convex continuous nonnegative functions
    on nonempty closed `seg`-convex sets, with explicit specializations to finite barycenters,
    circumcenters of nonempty bounded sets, and nearest-point projections;
(3) Directional pairing `dirPairing`: convexity of `s ↦ d(x, [o, y]_s)^2 - s^2 d(o, y)^2`,
    monotonicity and `s ↓ 0` limit of the difference quotient, lower bound at `s = 1`,
    Cauchy–Schwarz upper bound, diagonal value, and global `ρ ∈ [0, 1]` quadratic lower bound;
(4) Closure of `SquaredMidpointSpace` under finite weighted `ℓ₂`-products and pointed ultralimits
    with coordinatewise segments and commuting finite barycenters. -/
theorem squared_midpoint_consequences :
    -- (1) Strong convexity for all s ∈ [0, 1] and geodesic properties
    (∀ (X : Type) [MetricSpace X] [SquaredMidpointSpace X],
      (∀ (x y z : X) (s : ℝ), 0 ≤ s → s ≤ 1 →
        dist z (SquaredMidpointSpace.seg x y s) ^ 2 ≤
          (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2) ∧
      (∀ (x y z : X) (s : ℝ), 0 ≤ s → s ≤ 1 →
        dist x z = s * dist x y → dist z y = (1 - s) * dist x y →
        z = SquaredMidpointSpace.seg x y s) ∧
      (∀ x y : X,
        SquaredMidpointSpace.seg x y 0 = x ∧
        SquaredMidpointSpace.seg x y 1 = y ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          SquaredMidpointSpace.seg x y s = SquaredMidpointSpace.seg y x (1 - s)) ∧
      (∀ (x y : X) (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        dist (SquaredMidpointSpace.seg x y a) (SquaredMidpointSpace.seg x y b) =
          |b - a| * dist x y) ∧
      (∀ (x y : X) (a b t : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ t → t ≤ 1 →
        SquaredMidpointSpace.seg (SquaredMidpointSpace.seg x y a)
          (SquaredMidpointSpace.seg x y b) t =
          SquaredMidpointSpace.seg x y ((1 - t) * a + t * b)) ∧
      (∀ x y : X, ContinuousOn (SquaredMidpointSpace.seg x y) (Set.Icc 0 1)) ∧
      (∀ (x y x' y' : X) (s : ℝ), 0 ≤ s → s ≤ 1 →
        dist (SquaredMidpointSpace.seg x y s) (SquaredMidpointSpace.seg x' y' s) ≤
          (1 - s) * dist x x' + s * dist y y') ∧
      (∀ C : Set X, IsClosed C →
        (∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C) →
        ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)) ∧
    -- (2) Unique minimizer + variance inequality; barycenters, circumcenters, projections
    (∀ (X : Type) [MetricSpace X] [SquaredMidpointSpace X],
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ (V : X → ℝ) (α : ℝ), ContinuousOn V C → (∀ z ∈ C, 0 ≤ V z) → 0 < α →
          (∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            V (SquaredMidpointSpace.seg z₁ z₂ s) ≤
              (1 - s) * V z₁ + s * V z₂ - α * s * (1 - s) * dist z₁ z₂ ^ 2) →
          ∃! b : X, b ∈ C ∧ ∀ z ∈ C, V b + α * dist z b ^ 2 ≤ V z) ∧
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (y : ι → X),
          (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
          ∃! b : X, b ∈ C ∧ ∀ z ∈ C,
            (∑ i, p i * dist b (y i) ^ 2) + dist z b ^ 2 ≤ ∑ i, p i * dist z (y i) ^ 2) ∧
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ (S : Set X), S.Nonempty → Bornology.IsBounded S →
          ∃! b : X, b ∈ C ∧ ∀ z ∈ C,
            sSup ((fun y => dist b y ^ 2) '' S) + dist z b ^ 2 ≤
              sSup ((fun y => dist z y ^ 2) '' S)) ∧
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ x : X, ∃! b : X, b ∈ C ∧ ∀ c ∈ C, dist x b ^ 2 + dist b c ^ 2 ≤ dist x c ^ 2)) ∧
    -- (3) Directional pairing `dirPairing`
    (∀ (X : Type) [MetricSpace X] [SquaredMidpointSpace X] (o x y : X),
      (∀ a b t : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ t → t ≤ 1 →
        let f : ℝ → ℝ :=
          fun s => dist x (SquaredMidpointSpace.seg o y s) ^ 2 - s ^ 2 * dist o y ^ 2
        f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b) ∧
      (∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
        (dist o x ^ 2 + s₂ ^ 2 * dist o y ^ 2 -
          dist x (SquaredMidpointSpace.seg o y s₂) ^ 2) / (2 * s₂) ≤
        (dist o x ^ 2 + s₁ ^ 2 * dist o y ^ 2 -
          dist x (SquaredMidpointSpace.seg o y s₁) ^ 2) / (2 * s₁)) ∧
      Tendsto (fun s : ℝ =>
        (dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
          dist x (SquaredMidpointSpace.seg o y s) ^ 2) / (2 * s))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (dirPairing o x y)) ∧
      (1 / 2) * (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) ≤ dirPairing o x y ∧
      dirPairing o x y ≤ dist o x * dist o y ∧
      dirPairing o x x = dist o x ^ 2 ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        dist o x ^ 2 - 2 * ρ * dirPairing o x y + ρ ^ 2 * dist o y ^ 2 ≤
          dist x (SquaredMidpointSpace.seg o y ρ) ^ 2)) ∧
    -- (4a) Weighted ℓ₂-products
    (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, SquaredMidpointSpace (X i)],
        ∃ (instM : MetricSpace (∀ i, X i)) (instS : @SquaredMidpointSpace (∀ i, X i) instM),
          (∀ f g : ∀ i, X i,
            @dist _ instM.toDist f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2) ∧
          (∀ (f g : ∀ i, X i) (s : ℝ) (i : ι),
            @SquaredMidpointSpace.seg _ instM instS f g s i =
              SquaredMidpointSpace.seg (f i) (g i) s) ∧
          (∀ {κ : Type} [Fintype κ] (p : κ → ℝ) (y : κ → ∀ i, X i) (b : ∀ i, X i),
            (∀ k, 0 ≤ p k) → (∑ k, p k = 1) →
            (∀ i, ∀ z : X i,
              (∑ k, p k * dist (b i) (y k i) ^ 2) + dist z (b i) ^ 2 ≤
                ∑ k, p k * dist z (y k i) ^ 2) →
            ∀ g : ∀ i, X i,
              (∑ k, p k * @dist _ instM.toDist b (y k) ^ 2) + @dist _ instM.toDist g b ^ 2 ≤
                ∑ k, p k * @dist _ instM.toDist g (y k) ^ 2)) ∧
    -- (4b) Pointed ultralimits
    (∀ (X : ℕ → Type) [∀ n, MetricSpace (X n)] [∀ n, SquaredMidpointSpace (X n)]
        (p : ∀ n, X n) (u : Ultrafilter ℕ),
      let B := { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p n) ≤ M }
      ∃ (Y : Type) (instM : MetricSpace Y) (instS : @SquaredMidpointSpace Y instM)
        (mk : B → Y),
        Function.Surjective mk ∧
        (∀ x y : B,
          Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (@dist Y instM.toDist (mk x) (mk y)))) ∧
        (∀ (x y : B) (s : ℝ), 0 ≤ s → s ≤ 1 →
          ∃ hseg : ∃ M : ℝ, ∀ n, dist (SquaredMidpointSpace.seg (x.1 n) (y.1 n) s) (p n) ≤ M,
            @SquaredMidpointSpace.seg Y instM instS (mk x) (mk y) s =
              mk ⟨fun n => SquaredMidpointSpace.seg (x.1 n) (y.1 n) s, hseg⟩) ∧
        (∀ {κ : Type} [Fintype κ] (w : κ → ℝ) (y : κ → B) (b : ∀ n, X n),
          (∀ k, 0 ≤ w k) → (∑ k, w k = 1) →
          (∀ n, ∀ z : X n,
            (∑ k, w k * dist (b n) ((y k).1 n) ^ 2) + dist z (b n) ^ 2 ≤
              ∑ k, w k * dist z ((y k).1 n) ^ 2) →
          ∃ hb : ∃ M : ℝ, ∀ n, dist (b n) (p n) ≤ M,
            ∀ z : Y,
              (∑ k, w k * @dist Y instM.toDist (mk ⟨b, hb⟩) (mk (y k)) ^ 2) +
                @dist Y instM.toDist z (mk ⟨b, hb⟩) ^ 2 ≤
                ∑ k, w k * @dist Y instM.toDist z (mk (y k)) ^ 2)) := by
  sorry

end SimpleOmega94
