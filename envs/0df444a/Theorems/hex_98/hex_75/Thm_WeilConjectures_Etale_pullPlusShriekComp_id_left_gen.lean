-- Prove2me | Theorems.hex_98.hex_75.Thm_WeilConjectures_Etale_pullPlusShriekComp_id_left_gen
-- name    : WeilConjectures.Etale.pullPlusShriekComp_id_left_gen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:07.154271+00:00
-- url     : https://prove2.me/theorems/9875ba64-48d3-59a4-9540-e1654a5b2848
-- title:
--   Unit axiom for the composition of extensions by zero, general form
-- statement:
--   Form of `pullPlusShriekComp_id_left` for an arbitrary $v=u$ and an isomorphism $c:v_!\cong u_!1_!$ satisfying the unit condition on sheaves.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_7d.Def_WeilConjectures_Etale_PullPlusShriekCompIdLeftDefs

attribute [local instance] WeilConjectures.Etale.sq1dShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.pullPlusShriekComp_id_left_gen {X T : Scheme.{0}} (u v : X ⟶ T) [IsOpenImmersion u]
    [IsOpenImmersion v] (hv : v = u) (c : shriek v ≅ shriek (𝟙 X) ⋙ shriek u)
    (hc : c.hom ≫ Functor.whiskerRight (shriekIdIso X).hom (shriek u) ≫
      (Functor.leftUnitor (shriek u)).hom = eqToHom (by subst hv; rfl)) :
    (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
        (X := pullPlus (shriek v)) (Y := pullPlus (shriek (𝟙 X)) ⋙ pullPlus (shriek u))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedNatIso c ≪≫ (derivedCompIso (shriek (𝟙 X)) (shriek u)).symm))).hom ≫
      Functor.whiskerRight (shriekIdPlus X).hom (pullPlus (shriek u)) ≫
        (Functor.leftUnitor _).hom = eqToHom (by subst hv; rfl) := by sorry
