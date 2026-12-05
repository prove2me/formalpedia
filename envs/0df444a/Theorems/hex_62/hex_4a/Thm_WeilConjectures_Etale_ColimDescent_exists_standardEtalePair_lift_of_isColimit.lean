-- Prove2me | Theorems.hex_62.hex_4a.Thm_WeilConjectures_Etale_ColimDescent_exists_standardEtalePair_lift_of_isColimit
-- name    : WeilConjectures.Etale.ColimDescent.exists_standardEtalePair_lift_of_isColimit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:05.4988+00:00
-- url     : https://prove2.me/theorems/624a33ba-a7ed-5b8d-bc08-929c031cb14f
-- title:
--   A standard étale presentation over a filtered colimit of rings descends to a finite stage (colimit hypothesis explicit)
-- statement:
--   Let $F:I\to\mathrm{CommRing}$ be a diagram over a filtered category $I$, and let $c$ be a cocone over $F$ that is a colimit cocone (hypothesis `hc : IsColimit c`, an explicit argument of the statement) and is preserved by the forgetful functor to sets. For every standard étale pair $P=(f,g)$ over $R=c.\mathrm{pt}=\operatorname{colim}_iF(i)$ (Mathlib's `StandardEtalePair`: $f$ monic, $f'$ invertible in $R[X]_g/(f)$), there exist $i\in I$ and a standard étale pair $Q$ over $F(i)$ whose two polynomials map to $f$ and $g$ under $F(i)\to R$.
--
--   Formalization Note: this statement completes an earlier published version that was stated without the colimit hypothesis.
-- source:
--   Standard limit argument (finitely many coefficients and the invertibility relation descend to a finite stage of a filtered colimit); auxiliary lemma of this formalization, no specific source checked. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial
universe u
variable {I : Type*} [Category I] [IsFiltered I] {F : I ⥤ CommRingCat.{u}} {c : Cocone F}
  [PreservesColimit F (forget CommRingCat.{u})]
  (hc : IsColimit c)
include hc

theorem WeilConjectures.Etale.ColimDescent.exists_standardEtalePair_lift_of_isColimit (P : StandardEtalePair c.pt) :
    ∃ (i : I) (Q : StandardEtalePair (F.obj i)),
      Q.f.map (c.ι.app i).hom = P.f ∧ Q.g.map (c.ι.app i).hom = P.g := by sorry
