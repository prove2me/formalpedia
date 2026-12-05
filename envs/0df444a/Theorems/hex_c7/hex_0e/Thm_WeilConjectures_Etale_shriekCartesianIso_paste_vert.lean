-- Prove2me | Theorems.hex_c7.hex_0e.Thm_WeilConjectures_Etale_shriekCartesianIso_paste_vert
-- name    : WeilConjectures.Etale.shriekCartesianIso_paste_vert
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:29.762721+00:00
-- url     : https://prove2.me/theorems/c70e59bc-9a50-5e65-974e-b6a8fe6d3ec5
-- title:
--   The base change isomorphism of $j_!$ on sheaves is transitive for vertical pasting
-- statement:
--   Same statement as `shriekBaseChangePlus_paste_vert` for the base change isomorphism $v_P^*j_!\cong j'_!v_U^*$ on abelian sheaves (`shriekCartesianIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Remark 21.19.5 (tag 0E47), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso restrCartesianPushforwardIso)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}

theorem WeilConjectures.Etale.shriekCartesianIso_paste_vert (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX) :
    (shriekCartesianIso (j ≫ jP) vX vU (j' ≫ jP') (hj.paste_vert hP)).hom =
      Functor.whiskerRight (shriekCompIso j jP).hom (smallEtalePullback vX) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (shriek j) (shriekCartesianIso jP vX vP jP' hP).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (shriekCartesianIso j vP vU j' hj).hom (shriek jP') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (smallEtalePullback vU) (shriekCompIso j' jP').inv := by sorry
