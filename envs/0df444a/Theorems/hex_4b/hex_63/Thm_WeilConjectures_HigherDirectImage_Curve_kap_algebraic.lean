-- Prove2me | Theorems.hex_4b.hex_63.Thm_WeilConjectures_HigherDirectImage_Curve_kap_algebraic
-- name    : WeilConjectures.HigherDirectImage.Curve.kap_algebraic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:20:48.995994+00:00
-- url     : https://prove2.me/theorems/4b63a721-7bb2-5a7a-b68e-4036fb600ad9
-- title:
--   The residue field of $O^{sh}_{\bar t}$ is algebraic over $A$
-- statement:
--   Every element of the residue field $\kappa_{\bar t}$ of $O^{sh}_{\bar t}$ is a root of a nonzero polynomial with coefficients in the image of $A$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.5 (tag 00UW), p. 406. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS) and Lemma 33.1 (tag 04HX), p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_db.Def_WeilConjectures_HigherDirectImage_CurveAlg

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A]
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
variable (t)

theorem WeilConjectures.HigherDirectImage.Curve.kap_algebraic (y : kap t) :
    ∃ q : A[X], q.map (phiKap t) ≠ 0 ∧ (q.map (phiKap t)).eval y = 0 := by sorry
