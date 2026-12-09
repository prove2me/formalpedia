-- Prove2me | Theorems.hex_99.hex_cb.Thm_RamanujanPetersson_ThetaCube_cube_theta_degree_relations
-- name    : RamanujanPetersson.ThetaCube.cube_theta_degree_relations
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:22:34.732281+00:00
-- url     : https://prove2.me/theorems/99cb985a-79a8-5778-a591-cafd3f8bf124
-- title:
--   Theorem of the cube for theta on Weil's Jacobian: for $D' = \tau_{x_0}^*\Theta + (\tau_{x_0}[-1])^*\Theta$, $(D'^g) \ne 0$, $(G(\pi)^*D')^g = \deg G(\pi) \cdot (D'^g)$, quadratic relation
-- statement:
--   Let $K$ be an algebraically closed field and $F/K$ a function field in one variable, given as a finite separable extension of the rational function field $K(X)$ (`FunctionField K F`, `Algebra.IsSeparable (RatFunc K) F`), of genus $g_F$ = `genusFK K F` $\ge 1$ (the genus of the library's Riemann-Roch data of $F/K$). A place of $F$ (`Place K F`) is a height-one prime of the integral closure of $K[X]$ in $F$ or of the integral closure of the valuation ring of $K(X)$ at infinity.
--
--   $J$ = `Jac K F` is the Jacobian of $F$: a commutative group object in schemes over $\operatorname{Spec} K$ (an object of `Over (Spec K)`) built from Weil's birational group law on the $g_F$-th symmetric power of the affine curve (Weil's group chunk theorem). Its $K$-points are the morphisms $𝟙 \to J$ over $\operatorname{Spec} K$, and `pt J x` is the closed point of the underlying scheme $J$ hit by the $K$-point $x$. For a place $P_0$, $W = W_{g_F-1}$ = `W P0` $\subseteq J$ is the image of $\Phi_{g_F-1}\colon X_1^{g_F-1} \to J$, $(t_i) \mapsto \sum_i ([t_i] - [P_0])$, where $X_1$ is the complete curve of $F$; it is closed and irreducible, and $\Theta$ = `Theta P0` is the prime cycle at its generic point (the theta divisor). Cycles on $J$ are Mathlib's `AlgebraicCycle (Jac K F).left ℤ` (locally finitely supported $\mathbb{Z}$-valued functions on the points of the scheme).
--
--   For a $K$-point $x_0$ let $\tau_{x_0}$ = `transl J x0` be the translation $y \mapsto y \cdot x_0$ and $[-1]$ the inverse map, and let $D' = \tau_{x_0}^*\Theta + ([-1] \circ \tau_{x_0})^*\Theta$, a symmetric translate of $2\Theta$ (the Weil-divisor pull-back along the automorphisms $\tau_{x_0}$ and $[-1] \circ \tau_{x_0}$). For a morphism of group objects $\pi\colon J \to J$ (`IsMonHom π`) and $G = \sum_n a_n X^n \in \mathbb{Z}[X]$, $G(\pi)$ = `IsogDegB.polyEnd π G` $= \prod_n (\pi^{\circ n})^{a_n}$ in the commutative group of endomorphisms (i.e. $\sum_n a_n \pi^n$ written additively), and `cD P0 x0 π G` $= G(\pi)^* D'$, the pull-back of the Weil divisor $D'$ along $G(\pi)$: the cycle whose value at $x$ is the order at $x$ of the pulled-back local equation of $D'$ at $G(\pi)(x)$, defined when the support of $D'$ avoids the image of the generic point (and $0$ otherwise). `IsogDegA.degree f` is $[K(J) : f^*K(J)]$ for a dominant $f$ and $0$ otherwise.
--
--   Intersection numbers: if every point of $J$ has height $\le g$ (`hdim`, i.e. $\dim J \le g$), `formTh K F g hdim` is the $\mathbb{Z}$-multilinear form on $g$-tuples of cycles on $J$ that sends prime divisors $Z_1, \dots, Z_g$ to the intersection number $(Z_1 \cdots Z_g)$, defined as the length of the (finite) intersection of generic translates $Z_1 c_1 \cap \dots \cap Z_g c_g$ (constant on a nonempty open set of $(c_i) \in J^g$ by generic flatness), extended multilinearly (and $0$ when some $Z_i$ is all of $J$). `DegPoly.numKer I` is the numerical kernel of a $g$-linear form $I$: the cycles $u$ with $I(w_1, \dots, u, \dots, w_g) = 0$ for every slot and every $w$.
--
--   Theorem. There are a place $P_0$ and a $K$-point $x_0 \notin W$ such that for every $g$ with $\dim J \le g$ and every group endomorphism $\pi$ of $J$, with $c(G) := G(\pi)^* D'$ and $I$ := `formTh K F g hdim`:
--   (1) if moreover some point of $J$ has height $\ge g$ (so $g = \dim J$), then $(D'^g) = I(c(1), \dots, c(1)) \ne 0$;
--   (2) projection formula: $I(c(G), \dots, c(G)) = \deg G(\pi) \cdot I(c(1), \dots, c(1))$ for every $G$;
--   (3) quadratic relation: for all $a, b \in \mathbb{Z}[X]$ there is a cycle $e$ with $c(na + b) - (n^2 c(a) + n e + c(b))$ numerically trivial for every $n \in \mathbb{Z}$;
--   (4) $c(0)$ is numerically trivial.
--
--   Relation (3) comes from the theorem of the cube for $\Theta$, proved without cohomology: for generic $x_0$ a positive multiple of the cube divisor $\sum_{\emptyset \ne S \subseteq \{1,2,3\}} (-1)^{|S|+1} m_S^*\tau_{x_0}^*\Theta$ on $J^3$ ($m_S$ the partial sums) is principal, shown by pulling back along $X_1^{3g_F} \to J^3$ and descending determinants of Riemann-Roch bases. Together (1)-(4) are the inputs of Weil's argument that $G \mapsto \deg G(\pi)$ is a polynomial of degree $2\dim J$ (Weil's proof of the Riemann hypothesis for curves). The hypotheses are satisfiable: $J$ is proper of finite dimension (so a $g$ with $g = \dim J$ exists) and $\pi = $ identity is allowed. All objects are the published Definitions imported in the preamble.
-- source:
--   A. Weil, Variétés abéliennes et courbes algébriques (1948), theorem of the cube and the degree of $\deg G(\pi)$; J. S. Milne, Abelian Varieties and Jacobian Varieties (in Arithmetic Geometry, Springer 1986); D. Mumford, Abelian Varieties, section 6 (theorem of the cube) and section 19 (degrees); lemmas L40-L42 of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_0a.hex_46.Def_RPLib_F2_064
set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
open RamanujanPetersson
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare RamanujanPetersson.ThetaCube
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

theorem RamanujanPetersson.ThetaCube.cube_theta_degree_relations
    {K : Type u} [Field K] [DecidableEq (RatFunc K)]
    {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]
    (hg : 0 < genusFK K F) :
    ∃ (P0 : Place K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F), pt (Jac K F) x0 ∉ W P0 ∧
      ∀ (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g) (π : Jac K F ⟶ Jac K F) [IsMonHom π],
        ((∃ x : (Jac K F).left, (g : ℕ∞) ≤ Order.height x) → formTh K F g hdim (fun _ => cD P0 x0 π 1) ≠ 0) ∧
        (∀ G : ℤ[X], formTh K F g hdim (fun _ => cD P0 x0 π G) =
          (IsogDegA.degree (IsogDegB.polyEnd π G).left : ℤ) * formTh K F g hdim (fun _ => cD P0 x0 π 1)) ∧
        (∀ a b : ℤ[X], ∃ e : AlgebraicCycle (Jac K F).left ℤ, ∀ n : ℤ,
          cD P0 x0 π (n * a + b) - (n ^ 2 • cD P0 x0 π a + n • e + cD P0 x0 π b) ∈
            DegPoly.numKer (formTh K F g hdim)) ∧
        cD P0 x0 π 0 ∈ DegPoly.numKer (formTh K F g hdim) := by
  sorry
