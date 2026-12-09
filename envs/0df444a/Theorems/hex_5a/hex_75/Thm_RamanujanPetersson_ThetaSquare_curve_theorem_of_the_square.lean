-- Prove2me | Theorems.hex_5a.hex_75.Thm_RamanujanPetersson_ThetaSquare_curve_theorem_of_the_square
-- name    : RamanujanPetersson.ThetaSquare.curve_theorem_of_the_square
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:09:51.267991+00:00
-- url     : https://prove2.me/theorems/5a755f0f-9431-530c-b927-c8728ab8fe93
-- title:
--   Theorem of the square on a curve: if $e_1e_2 = e_3e_4$ in the Jacobian (good points), then $f_{e_1}^*\Theta + f_{e_2}^*\Theta - f_{e_3}^*\Theta - f_{e_4}^*\Theta = G_1 + G_2 - G_3 - G_4$ is principal
-- statement:
--   Let $K$ be an algebraically closed field and $F/K$ a function field in one variable, given as a finite separable extension of the rational function field $K(X)$ (`FunctionField K F`, `Algebra.IsSeparable (RatFunc K) F`). A place of $F$ (`Place K F`) is a height-one prime of the integral closure of $K[X]$ in $F$ or of the integral closure of the valuation ring of $K(X)$ at infinity; a divisor (`Places.Divisor K F`) is a finitely supported function from places to $\mathbb{Z}$. From the library's Riemann-Roch data of $F/K$: `genusFK K F` $= g$ is the genus, `ellFK K F D` $= \ell(D) = \dim_K L(D)$, `IsCanonicalFK K F W0` says that $W_0$ is a canonical divisor, `PrincK K F` is the subgroup of principal divisors, `PicK K F` the divisor class group, `clsK K F D` the class of $D$ and `Pic0K K F` the subgroup of degree-zero classes. Assume $g \ge 1$ and fix a place $P_0$ and a canonical divisor $W_0$.
--
--   $J$ = `Jac K F` is the Jacobian of $F$, a group object in schemes over $\operatorname{Spec} K$ built from Weil's birational group law on the $g$-th symmetric power of the affine curve (its dense open chunk $X_0$ has coordinate ring `LawRing K F` $= S_g[1/u_0]$, where $S_g$ is the ring of symmetric tensors in $g$ copies of the affine coordinate ring); `jacPicEquiv K F` is the group isomorphism from the $K$-points of $J$ (morphisms $𝟙 \to J$ over $\operatorname{Spec} K$) to $\operatorname{Pic}^0(F)$. $X_1$ = `X1 K F` is the complete curve as a scheme over $K$ (`X1O K F` the same object over $\operatorname{Spec} K$), and `kPl q` is the place of a $K$-point $q$ of $X_1$. Let $W \subseteq J$ be the image of $\Phi_{g-1}\colon X_1^{g-1} \to J$, $(t_i) \mapsto \sum_i ([t_i] - [P_0])$, a closed irreducible subset, and $\Theta$ = `Theta P0` the prime cycle (Weil divisor) on $J$ at the generic point of $W$: the theta divisor. For a $K$-point $e$ of $J$ let $f_e\colon X_1 \to J$, $p \mapsto [p - P_0] \cdot e$ (`feX P0 e`, the Abel-Jacobi map translated by $e$), and $D_e$ = `Dc P0 e` $= f_e^*\Theta$, the pull-back of the Weil divisor $\Theta$ to $X_1$ (`cpull`: the cycle whose value at $x$ is the order at $x$ of the pulled-back local equation of $\Theta$ at $f_e(x)$; it is defined as $0$ unless $\Theta$ is a Weil divisor whose support avoids $f_e$ of the generic point).
--
--   Call $e$ good for a divisor $G$ (`IsGoodFor P0 W0 e G`) if: $G \ge 0$, $\deg G = g$, $\ell(G) = 1$ and $G(v) \le 1$ for every place $v$; the class of $e$ (through `jacPicEquiv`) equals $[W_0 - G] - (g-2)[P_0]$ in `PicK K F`; $f_e$ avoids $\Theta$ (`Avoid`: some open set containing the image of the generic point of $X_1$ carries no point of the support of $\Theta$); and for every $v$ with $G(v) \ge 1$, $\ell(W_0 - G + 2v) = 1$ and the class of $W_0 - G + 2v$ is the class of the reduced divisor `Zdiv` of the support (`ptSet`) of the $g$ points given by some $K$-point of $X_0$ (a $K$-algebra map `LawRing K F →ₐ[K] K`, restricted to $S_g$).
--
--   Theorem (the theorem of the square on the curve). Let $e_1, e_2, e_3, e_4$ be $K$-points of $J$ with $e_i$ good for $G_i$ ($i = 1, \dots, 4$) and $e_1 e_2 = e_3 e_4$ in the group of $K$-points of $J$. Then (1) $G_1 + G_2 - G_3 - G_4$ is a principal divisor; (2) for every $K$-point $q$ of $X_1$ the cycle $D_{e_1} + D_{e_2} - D_{e_3} - D_{e_4}$ takes at the closed point of $q$ the value $(G_1 + G_2 - G_3 - G_4)(\mathrm{kPl}\,q)$; and (3) this cycle is $0$ at the generic point of $X_1$. That is, $f_{e_1}^*\Theta + f_{e_2}^*\Theta - f_{e_3}^*\Theta - f_{e_4}^*\Theta$ is the principal divisor $G_1 + G_2 - G_3 - G_4$ on the curve (the restriction to the curve of the theorem of the square $\Theta_{e_1} + \Theta_{e_2} \sim \Theta_{e_3} + \Theta_{e_4}$; Milne, Jacobian Varieties, III.6.7 for the value of $f_e^*\Theta$ at closed points).
--
--   The hypotheses can be met: the same library proves that the good points are dense in $J$ (an open dense subset of $J$ with a $K$-point, every $K$-point of which is good for a suitable $G$), and $e_3 = e_1$, $e_4 = e_2$ already satisfies $e_1 e_2 = e_3 e_4$. All objects are the published Definitions imported in the preamble.
-- source:
--   J. S. Milne, Jacobian Varieties (in Arithmetic Geometry, Springer 1986), sections 5-6 (Riemann's theorem, the theta divisor, the theorem of the square); A. Weil, Variétés abéliennes et courbes algébriques; lemma L39 of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_ba.hex_4f.Def_RPLib_FX_Lisse2D_148

set_option autoImplicit false

universe u

open IsDedekindDomain Polynomial Module
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson
open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
  RamanujanPetersson.ThetaSquare

theorem RamanujanPetersson.ThetaSquare.curve_theorem_of_the_square
    {K : Type u} [Field K] [DecidableEq (RatFunc K)]
    {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]
    (hg : 0 < genusFK K F) (P0 : Place K F) {W0 G1 G2 G3 G4 : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) {e1 e2 e3 e4 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (h1 : IsGoodFor P0 W0 e1 G1) (h2 : IsGoodFor P0 W0 e2 G2) (h3 : IsGoodFor P0 W0 e3 G3)
    (h4 : IsGoodFor P0 W0 e4 G4) (h : e1 * e2 = e3 * e4) :
    G1 + G2 - G3 - G4 ∈ PrincK K F ∧
      (∀ q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F,
        (Dc P0 e1 + Dc P0 e2 - Dc P0 e3 - Dc P0 e4) (q.left (IsLocalRing.closedPoint K)) =
          (G1 + G2 - G3 - G4) (kPl q)) ∧
      (Dc P0 e1 + Dc P0 e2 - Dc P0 e3 - Dc P0 e4) (genericPoint (X1 K F)) = 0 := by
  sorry
