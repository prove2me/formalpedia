-- Prove2me | Theorems.hex_73.hex_3a.Thm_WeilConjectures_Etale_shriekIdPlus_hom_app_quotient
-- name    : WeilConjectures.Etale.shriekIdPlus_hom_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:12.952608+00:00
-- url     : https://prove2.me/theorems/733abfa6-3929-510a-b443-f78b38c12852
-- title:
--   The identification $(1_X)_!\cong\mathrm{id}$ on $D^+$ on the image of a complex
-- statement:
--   For a bounded below complex $L$ of abelian sheaves on $X$, the identification $(1_X)_!^+\cong\mathrm{id}$ at the image of $L$ is the image of the termwise identification $(1_X)_!\cong\mathrm{id}$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_25.Def_WeilConjectures_Etale_ShriekBaseChangePlusIdDefs

attribute [local instance] WeilConjectures.Etale.o3bc5gaShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (pullFactors)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriekIdPlus_hom_app_quotient {X : Scheme.{0}}
    (L : CochainComplex.Plus (SmallEtaleAbelianSheaf X)) :
    (shriekIdPlus X).hom.app (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj L)) =
      (pullFactors (shriek (𝟙 X))).hom.app ((HomotopyCategory.Plus.quotient _).obj L) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map
          (X := (shriek (𝟙 X)).mapCochainComplexPlus.obj L) (Y := L)
          (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex (shriekIdIso X).hom
            (ComplexShape.up ℤ)).app L.obj))) := by sorry
