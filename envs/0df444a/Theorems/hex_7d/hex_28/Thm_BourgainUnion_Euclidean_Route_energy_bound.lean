-- Prove2me | Theorems.hex_7d.hex_28.Thm_BourgainUnion_Euclidean_Route_energy_bound
-- name    : BourgainUnion.Euclidean.Route.energy_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:12.797924+00:00
-- url     : https://prove2.me/theorems/7d285af6-62cd-4c18-a2f3-825bcdd70e53
-- title:
--   Eliminating one Euclidean set: energy of the harmonic extension (Lemma 4.6)
-- statement:
--   Let $(X,d)$ be a finite pseudometric space and $A,B\subseteq X$ disjoint with $A\neq\emptyset$, where $B$ is Euclidean, i.e. there are vectors $z_b\in\ell_2$ with $\|z_b-z_{b'}\|=d(b,b')$ for $b,b'\in B$. Let $w_{bb'}=w_{b'b}\ge0$ be weights on pairs inside $B$ and $c_{ab}\ge0$ weights on pairs $a\in A$, $b\in B$, such that every $b\in B$ has $\sum_{a\in A}c_{ab}>0$. Put
--   $$I=\tfrac12\sum_{b,b'\in B}w_{bb'}\,d(b,b')^2,\qquad J=\sum_{a\in A,\,b\in B}c_{ab}\,d(a,b)^2 .$$
--   Then every $1$-Lipschitz map $f:A\to\ell_2$ has an extension $F$ to $A\cup B$ with $F(b)\in\operatorname{conv}f(A)$ for $b\in B$ and
--   $$\tfrac12\sum_{b,b'\in B}w_{bb'}\|F(b)-F(b')\|^2+\sum_{a\in A,\,b\in B}c_{ab}\|F(a)-F(b)\|^2\;\le\;I+2J+\sqrt{2\pi IJ}.$$
--
--   This is Lemma 4.6 (inequality (9)) for graphs without edges inside $A$, combined with the energy identity (6) of Lemma 4.4: the left side is the energy of the harmonic extension $F$, which equals $E_{G_A}(f)\le E_{G_A}(d^2)$. It is the one-set step that drives the exponent $\eta_0$.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Lemma 4.6, eq. (9), pp. 16–18, with Lemma 4.4, eq. (6), p. 15

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- Lemma 4.6 in extension form: eliminating one Euclidean set `B` attached to `A` by crossing
weights `c` (each vertex of `B` attached) costs at most `I + 2J + sqrt(2 pi I J)` in energy. -/
theorem energy_bound {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (A B : Finset X) (hAB : Disjoint A B) (hA : A.Nonempty)
    (z : X → H2) (hz : ∀ b ∈ B, ∀ b' ∈ B, dist (z b) (z b') = dist b b')
    (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hws : ∀ x y, w x y = w y x)
    (c : X → X → ℝ) (hc : ∀ x y, 0 ≤ c x y) (hpos : ∀ b ∈ B, 0 < ∑ a ∈ A, c a b)
    (f : X → H2) (hf : LipOn 1 f (A : Set X)) :
    ∃ F : X → H2, Set.EqOn F f (A : Set X) ∧
      (∀ b ∈ B, F b ∈ convexHull ℝ (f '' (A : Set X))) ∧
      (1/2) * ∑ b ∈ B, ∑ b' ∈ B, w b b' * ‖F b - F b'‖ ^ 2 +
          ∑ a ∈ A, ∑ b ∈ B, c a b * ‖F a - F b‖ ^ 2 ≤
        (1/2) * ∑ b ∈ B, ∑ b' ∈ B, w b b' * dist b b' ^ 2 +
          2 * ∑ a ∈ A, ∑ b ∈ B, c a b * dist a b ^ 2 +
          Real.sqrt (2 * Real.pi * ((1/2) * ∑ b ∈ B, ∑ b' ∈ B, w b b' * dist b b' ^ 2) *
            (∑ a ∈ A, ∑ b ∈ B, c a b * dist a b ^ 2)) := by sorry

end BourgainUnion.Euclidean.Route
