-- Prove2me | Theorems.hex_c9.hex_9e.Thm_WeilConjectures_PoincareDuality_TraceFK_HFinite_restriction_square
-- name    : WeilConjectures.PoincareDuality.TraceFK.HFinite_restriction_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:30:47.608304+00:00
-- url     : https://prove2.me/theorems/c99efc5b-8262-504d-9be5-d7a32bad7055
-- title:
--   The finite-morphism isomorphism in cohomology commutes with restriction along a cartesian square
-- statement:
--   Let $Y'=Y\times_XX'$ with $f:Y\to X$ and $f':Y'\to X'$ finite, $g:X'\to X$, $g':Y'\to Y$. For an abelian sheaf $G$ on $Y_{\text{ét}}$, $q\in\mathbb N$ and $y\in H^q(X,f_*G)$, restricting the image of $y$ in $H^q(Y,G)$ along $g'$ equals the image in $H^q(Y',g'^*G)$ of the restriction of $y$ along $g$ composed with the base change map $g^*f_*G\to f'_*g'^*G$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.HFinite_restriction_square
    {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
    [IsFinite f] [IsFinite f'] (G : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (y : SmallEtaleCohomology X ((smallEtalePushforward f).obj G) q) :
    pullbackCoeff g' ((smallEtalePullbackPushforwardAdjunction g').unit.app G) q
      (HFiniteEquiv f G q y) =
    HFiniteEquiv f' ((smallEtalePullback g').obj G) q
      (pullbackCoeff g
        ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _ ((bcMap h).app G))
        q y) := by sorry
