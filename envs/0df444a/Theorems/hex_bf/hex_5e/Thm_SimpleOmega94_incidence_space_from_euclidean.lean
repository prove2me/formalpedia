-- Prove2me | Theorems.hex_bf.hex_5e.Thm_SimpleOmega94_incidence_space_from_euclidean
-- name    : SimpleOmega94.incidence_space_from_euclidean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:37:56.145978+00:00
-- url     : https://prove2.me/theorems/bf5e7f4c-3c0a-5eac-aa0b-71f6c03755d4
-- title:
--   Incidence spaces from Euclidean incidence inequality (Lemma 6.2)
-- statement:
--   Let $\mathbb{F}_q$ be a finite field of cardinality $q$. A squared-midpoint space $X$ is an *incidence space* for $\mathbb{F}_q$ if every finite placement of points and lines of (I1) $\mathrm{PG}(\ell - 1, q)$ ($\ell \ge 3$) or (I2) $\mathbb{F}_{q^R}^2$ ($R \ge 1$) with its $q + 1$ $\mathbb{F}_q$-directions satisfies the point–line energy bound
--   \[
--     e \;\ge\; \bigl(1 - q^{-1/2}\bigr)(A + B),
--   \]
--   where $o$ is the point barycenter, $A$ and $B$ are the mean squared distances of points and lines from $o$, and $e$ is the mean squared length of incident point–line edges. Prove the following (Lemma 6.2):
--
--   1. **Closed midpoint-closed subsets:** Every nonempty closed midpoint-closed subset $C \subseteq X$ of an incidence space is a squared-midpoint space and an incidence space.
--   2. **Weighted $\ell_2$-products:** Every finite weighted $\ell_2$-product of incidence spaces (with positive weights $w_i > 0$ and $d(f, g)^2 = \sum_i w_i d(f_i, g_i)^2$) is an incidence space.
--   3. **Pointed ultralimits:** Every pointed ultralimit $\lim_u (X_n, p_n)$ of incidence spaces is an incidence space.
--   4. **Deduction from the Euclidean point–line incidence inequality:** Let $K$ be an algebraically closed field containing $\mathbb{F}_q$. If a squared-midpoint space $X$ satisfies the Euclidean point–line incidence inequality
--   \[
--     \sum_{L \in \mathcal{L}(S)} K_L^2 \;\le\; \sum_{i \in S} (t_i - 1)\, d(o, x_i)^2
--   \]
--   for every finite subset $S \subset K^2$ ($|S| \ge 2$), placement $x : S \to X$, and point barycenter $o$, where $\mathcal{L}(S)$ is the set of secant lines meeting $S$ in at least $2$ points, $t_i$ is the number of secants through $i$, and $K_L$ is the directional cluster norm of $L$, then $X$ is an incidence space for $\mathbb{F}_q$.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option autoImplicit false

open Filter Topology BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Point–line energy bound and closure of incidence spaces (Lemma 6.2):**
(1) Closure of `IsIncidenceSpace Fq` under nonempty closed midpoint-closed subsets `C ⊆ X`
    (equipped with `Subtype.metricSpace` and `seg` restricted to `C` on `[0, 1]`);
(2) Closure of `IsIncidenceSpace Fq` under finite weighted `ℓ₂`-products `(∀ i, X i)` with
    positive weights `w i > 0` and squared distance `d(f, g)² = ∑ i, w i * d(f i, g i)²`;
(3) Closure of `IsIncidenceSpace Fq` under pointed ultralimits `(Y, instM, instS, mk)` along
    any ultrafilter `u : Ultrafilter ℕ`;
(4) Deduction of `IsIncidenceSpace Fq X` from the Euclidean point–line incidence inequality
    (Theorem 5.4) over any algebraically closed field `K` extending `Fq`. -/
theorem incidence_space_from_euclidean :
    -- (1) Closure under nonempty closed midpoint-closed subsets
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (X : Type) [MetricSpace X] [SquaredMidpointSpace X],
      IsIncidenceSpace Fq X →
      ∀ (C : Set X), C.Nonempty → IsClosed C →
        (∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C) →
        ∃ instS : SquaredMidpointSpace C,
          (∀ (u v : C) (s : ℝ), 0 ≤ s → s ≤ 1 →
            (@SquaredMidpointSpace.seg C _ instS u v s).1 =
              SquaredMidpointSpace.seg u.1 v.1 s) ∧
          @IsIncidenceSpace Fq _ _ C _ instS) ∧
    -- (2) Closure under finite weighted ℓ₂-products
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (ι : Type) [Fintype ι] (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, SquaredMidpointSpace (X i)],
        (∀ i, IsIncidenceSpace Fq (X i)) →
        ∀ (instM : MetricSpace (∀ i, X i))
          (instS : @SquaredMidpointSpace (∀ i, X i) instM),
          (∀ f g : ∀ i, X i,
            @dist _ instM.toDist f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2) →
          @IsIncidenceSpace Fq _ _ (∀ i, X i) instM instS) ∧
    -- (3) Closure under pointed ultralimits
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (X : ℕ → Type) [∀ n, MetricSpace (X n)] [∀ n, SquaredMidpointSpace (X n)],
      (∀ n, IsIncidenceSpace Fq (X n)) →
      ∀ (p : ∀ n, X n) (u : Ultrafilter ℕ),
        let B := { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p n) ≤ M }
        ∀ (Y : Type) (instM : MetricSpace Y) (instS : @SquaredMidpointSpace Y instM)
          (mk : B → Y),
          Function.Surjective mk →
          (∀ x y : B,
            Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (@dist Y instM.toDist (mk x) (mk y)))) →
          @IsIncidenceSpace Fq _ _ Y instM instS) ∧
    -- (4) Euclidean point–line incidence inequality ⇒ IsIncidenceSpace
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
        (X : Type) [MetricSpace X] [SquaredMidpointSpace X],
      let collinear : K × K → K × K → K × K → Prop :=
        fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
      let secants : Finset (K × K) → Finset (Finset (K × K)) :=
        fun S => ((S.product S).filter (fun p => p.1 ≠ p.2)).image
          (fun p => S.filter (fun c => collinear p.1 p.2 c))
      (∀ (S : Finset (K × K)), 2 ≤ S.card →
        ∀ (x : K × K → X) (o : X),
          (∀ z : X, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2) →
          ∑ L ∈ secants S, dirClusterNorm o x L ^ 2 ≤
            ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
              dist o (x i) ^ 2) →
      IsIncidenceSpace Fq X) := by
  sorry

end SimpleOmega94
