-- Prove2me | Theorems.hex_d6.hex_c7.Thm_WeilConjectures_Etale_affineLineHigherExcision_baseChange
-- name    : WeilConjectures.Etale.affineLineHigherExcision_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T16:00:30.455394+00:00
-- url     : https://prove2.me/theorems/d6c7b558-ca8f-5dc5-966c-767caa0a0c8f
-- title:
--   The excision isomorphism for the affine line commutes with base change
-- statement:
--   For a map $A\to A'$ and the cartesian squares relating $\mathbb A^1\subset\mathbb P^1$ over $A$ and $A'$, the base change map of $R^2(\iota_U,\pi)_!\Lambda$ followed by the excision isomorphism $R^2(\iota_U,\pi)_!\Lambda\cong R^2\pi_*\Lambda$ over $A'$ equals the excision over $A$ followed by the base change map of $R^2\pi_*\Lambda$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.16, pp. 219–220; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2, p. 221; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.9, p. 140. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_ab.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (affineLineHigherExcision)

set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.affineLineHigherExcision_baseChange {A A' : Type} [CommRing A] [CommRing A']
    {v : Spec (.of A') ⟶ Spec (.of A)} {g' : P1 A' ⟶ P1 A}
    {u : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJ : IsPullback u (P1.ιU A') (P1.ιU A) g') (hP : IsPullback g' (P1.π A') (P1.π A) v)
    (M : Ab.{1}) :
    (smallEtalePullback v).map ((affineLineHigherExcision A).hom.app M) ≫
        higherDirectImageBaseChange hP 2 (const (P1 A) M) ≫
        (higherDirectImage (P1.π A') 2).map (constIso g' M).hom =
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
          (const (Spec (.of (Polynomial A))) M) ≫
        (RfShriek.higher (P1.ιU A') (P1.π A') 2).map (constIso u M).hom ≫
        (affineLineHigherExcision A').hom.app M := by sorry
