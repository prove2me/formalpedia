-- Prove2me | Theorems.hex_5b.hex_88.Thm_BourgainUnion_Euclidean_Route_two_set_embed
-- name    : BourgainUnion.Euclidean.Route.two_set_embed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:32.691564+00:00
-- url     : https://prove2.me/theorems/5b883cce-ea50-4486-9190-3ca4a20a1179
-- title:
--   Union of two Euclidean sets embeds with distortion below $3.997$
-- statement:
--   Let $(X,d)$ be a metric space with $X=U_1\cup U_2$, where $U_1$ and $U_2$ are Euclidean (each embeds isometrically into $\ell_2$). Then there is $D<3.997$ such that $X$ embeds into $\ell_2$ with distortion $D$:
--   $$d(x,y)\le\|F(x)-F(y)\|\le D\,d(x,y)\qquad(x,y\in X).$$
--
--   This is the first clause of Theorem B.2, i.e. the $k=2$ part of Theorem 1.2. The proof takes $s=187/125$, $v=413/100$, $t^2=2s^2+v-1$, for which $(t^2-1)(s^2-2)>\pi/2$, extends both isometries by Lemma 4.7 and combines them with Lemma B.1, giving $c_2(X)^2\le(s^2+v)((s+1)^2+v)/v<15.975<3.997^2$.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Theorem B.2, pp. 31–32 (Euclidean clause), and Theorem 1.2, p. 2

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- The strict two-set clause of Theorem 1.2 (first half of Theorem B.2), for arbitrary metric
spaces. -/
theorem two_set_embed (X : Type*) [MetricSpace X] (U : Fin 2 → Set X) (hcover : Covers U)
    (hE : ∀ i, IsEuclidean (U i)) :
    ∃ D : ℝ, D < (3997/1000 : ℝ) ∧ Embeds (X := X) D := by sorry

end BourgainUnion.Euclidean.Route
