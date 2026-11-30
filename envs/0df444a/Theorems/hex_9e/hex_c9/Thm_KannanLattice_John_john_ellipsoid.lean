-- Prove2me | Theorems.hex_9e.hex_c9.Thm_KannanLattice_John_john_ellipsoid
-- name    : KannanLattice.John.john_ellipsoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:37.411645+00:00
-- url     : https://prove2.me/theorems/9ec91a6b-addf-5070-b301-84ca94470290
-- title:
--   John's theorem: a convex body lies between an ellipsoid and its $n$-fold dilation
-- statement:
--   Let $E$ be a real inner product space of finite dimension $n$, and let $K\subseteq E$ be a compact convex set with nonempty interior. Then there are an invertible linear map $A:E\to E$ and a point $c\in E$ such that the ellipsoid $\mathcal E=\{Ay+c : \|y\|\le 1\}$ satisfies
--
--   $$\mathcal E\subseteq K\subseteq \{Ay+c : \|y\|\le n\},$$
--
--   that is, $K$ contains the ellipsoid $\mathcal E$ and is contained in the dilation of $\mathcal E$ by the factor $n$ about its centre $c$. Equivalently, every $x\in K$ satisfies $\|A^{-1}(x-c)\|\le n$.
--
--   This is John's theorem in its non-symmetric form. In Kannan's proof of Theorem (5.5) it is used to make a lattice-free convex body well-rounded: after the linear change of variables $A^{-1}$, the body contains a unit ball and is contained in a concentric ball of radius $n$.
--
--   **Formalization Note** The ellipsoid is parametrised as the image of the closed unit ball under the affine map $y\mapsto Ay+c$ with $A$ a continuous linear equivalence; $n$ is `Module.finrank ℝ E`.
-- source:
--   F. John, Extremum problems with inequalities as subsidiary conditions, Studies and Essays presented to R. Courant (1948), 187-204; as used in R. Kannan, Minkowski's Convex Body Theorem and Integer Programming, Math. Oper. Res. 12(3) 1987, p. 28 (proof of Theorem 5.5), https://doi.org/10.1287/moor.12.3.415

import Mathlib

namespace KannanLattice.John

/-- John's theorem (1948), non-symmetric form with factor `n`: a compact convex set `K` with
nonempty interior in an `n`-dimensional real inner product space contains an ellipsoid
`A(B) + c` (`B` the closed unit ball, `A` an invertible linear map) and is contained in its
`n`-fold dilation `A(nB) + c` about the centre. -/
theorem john_ellipsoid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (hconv : Convex ℝ K) (hcpt : IsCompact K)
    (hint : (interior K).Nonempty) :
    ∃ (A : E ≃L[ℝ] E) (c : E), (∀ y : E, ‖y‖ ≤ 1 → A y + c ∈ K) ∧
      ∀ x ∈ K, ‖A.symm (x - c)‖ ≤ (Module.finrank ℝ E : ℝ) := by sorry

end KannanLattice.John
