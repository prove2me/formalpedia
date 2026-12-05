-- Prove2me | Theorems.hex_a1.hex_61.Thm_WeilConjectures_PoincareDuality_TraceFK_curve_relativeTransferClass_openFinite
-- name    : WeilConjectures.PoincareDuality.TraceFK.curve_relativeTransferClass_openFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:51.638731+00:00
-- url     : https://prove2.me/theorems/a16166d5-5c6d-5912-b760-1cdc54a16047
-- title:
--   The transferred class is computed by the ordinary trace with constant coefficients
-- statement:
--   Let $v:\mathbb P^1_\Omega\to\mathbb P^1_A$, $m>0$, and $(j,p)$ a finite model over $\mathbb P^1_\Omega$ ($j:U\to P$ open immersion, $p$ finite, $j\circ p$ flat of finite presentation). For $z\in H^2(P,j_!\mathbb Z/m)$, the relative curve transfer class of $z$ is the fibre class of the image of $z$ under the finite constant trace $p_*j_!\mathbb Z/m\to\mathbb Z/m$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Definitions.hex_67.hex_7b.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClassHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.HigherDirectImage
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.TraceFlat WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Curve

theorem WeilConjectures.PoincareDuality.TraceFK.curve_relativeTransferClass_openFinite
    {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
    (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m]
    {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ P1 Ω) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (z : ((shriek j).obj (constZN U m)).H 2) :
    relativeCurveTransferClass v m j p z =
      projectiveFibreClass v m
        (Sheaf.H.map (openFiniteConstTrace j p (ZN.{0} m)) 2
          ((HFiniteEquiv p ((shriek j).obj (constZN U m)) 2).symm z)) := by sorry
