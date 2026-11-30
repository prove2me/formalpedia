-- Prove2me | Theorems.hex_69.hex_3e.Thm_BourgainUnion_Euclidean_Route_terminal_of_extension
-- name    : BourgainUnion.Euclidean.Route.terminal_of_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:26.005783+00:00
-- url     : https://prove2.me/theorems/693e61a8-6825-4983-8c5c-7e4789b9cb3c
-- title:
--   From a Lipschitz extension to a terminal embedding (Lemma 3.1, general spaces)
-- statement:
--   Let $V$ be a nonempty subset of a pseudometric space $(X,d)$ and $D\ge1$. Suppose $\varphi:X\to\ell_2$ does not contract distances on $V$, i.e. $d(x,y)\le\|\varphi(x)-\varphi(y)\|$ for $x,y\in V$, and $F:X\to\ell_2$ agrees with $\varphi$ on $V$ and is $D$-Lipschitz on $X$. Then there is a $1$-Lipschitz $g:X\to\ell_2$ with
--   $$\|g(u)-g(x)\|\ge\frac{d(u,x)}{3\sqrt2\,D}\qquad(u\in V,\ x\in X),$$
--   i.e. a $3\sqrt2D$-terminal embedding for $V$.
--
--   This is Lemma 3.1 without the finiteness assumption; the map is $g=\frac1{\sqrt2}\big(\tfrac1DF\oplus_2 d(\cdot,V)\big)$ and nearest points are replaced by approximate ones.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Lemma 3.1, p. 11

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- Lemma 3.1 for arbitrary (pseudo)metric spaces. -/
theorem terminal_of_extension {X : Type*} [PseudoMetricSpace X]
    (V : Set X) (hV : V.Nonempty) (D : ℝ) (hD : 1 ≤ D) (φ F : X → H2)
    (hnoncontract : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ dist (φ x) (φ y))
    (hextend : Set.EqOn F φ V) (hF : LipOn D F Set.univ) :
    ∃ g : X → H2, Terminal V (3 * Real.sqrt 2 * D) g := by sorry

end BourgainUnion.Euclidean.Route
