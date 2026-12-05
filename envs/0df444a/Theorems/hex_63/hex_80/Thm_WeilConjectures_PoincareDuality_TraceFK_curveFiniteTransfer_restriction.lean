-- Prove2me | Theorems.hex_63.hex_80.Thm_WeilConjectures_PoincareDuality_TraceFK_curveFiniteTransfer_restriction
-- name    : WeilConjectures.PoincareDuality.TraceFK.curveFiniteTransfer_restriction
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:43.150204+00:00
-- url     : https://prove2.me/theorems/6380a030-a871-5709-aac9-c7fafbba8245
-- title:
--   Restriction of the finite trace with supports along a cartesian square
-- statement:
--   Consider two finite models $(j,p)$ and $(j',p')$, with $j:U\to P$, $p:P\to Y$, $j':U'\to P'$, $p':P'\to Y'$ ($j,j'$ open immersions, $p,p'$ finite, $j\circ p$ and $j'\circ p'$ flat and locally of finite presentation), related by cartesian squares $U'=U\times_PP'$ (maps $u,j'$) and $P'=P\times_YY'$ (maps $i,p'$) over $v:Y'\to Y$, and an abelian group $B$. For $z\in H^2(P,j_!B_U)$, restricting to $Y'$ the image of $z$ under the finite constant trace $p_*j_!B_U\to B_Y$ equals applying the trace of $(j',p')$ to the class obtained by restricting $z$ to $P'$ and identifying $i^*j_!B_U\cong j'_!B_{U'}$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
  (B : Ab.{1})
include hP

theorem WeilConjectures.PoincareDuality.TraceFK.curveFiniteTransfer_restriction
    (z : ((shriek j).obj (const U B)).H 2) :
    let C := (shriek j).obj (const U B)
    let C' := (shriek j').obj (const U' B)
    let e : (smallEtalePullback i).obj C ⟶ C' :=
      (shriekCartesianIso j i u j' hJ).hom.app (const U B) ≫
        (shriek j').map (constIso u B).hom
    pullbackCoeff v (betaConst v B) 2
      (Sheaf.H.map (openFiniteConstTrace j p B) 2 ((HFiniteEquiv p C 2).symm z)) =
    Sheaf.H.map (openFiniteConstTrace j' p' B) 2
      ((HFiniteEquiv p' C' 2).symm
        (Sheaf.H.map e 2
          (pullbackCoeff i ((smallEtalePullbackPushforwardAdjunction i).unit.app C) 2 z))) := by sorry
