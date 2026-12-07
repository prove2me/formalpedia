-- Prove2me | Theorems.hex_d9.hex_d0.Thm_WeilConjectures_CurveTrace_moduleModelNativeHomologyIso_naturality
-- name    : WeilConjectures.CurveTrace.moduleModelNativeHomologyIso_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:47.514136+00:00
-- url     : https://prove2.me/theorems/d9d023c1-b7d0-52f3-b800-e70b03dafd5e
-- title:
--   Naturality of the homology of a module model
-- statement:
--   The identification of the homology of a module model $P$ with the homology of the corresponding derived object is natural with respect to a map $\varphi$ of models and the corresponding derived map $d$.
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_eb.Def_WeilConjectures_CurveTrace_PerfectModuleDerivedHomologyNaturality
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

open WeilConjectures
open WeilConjectures.CurveTrace
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb
variable {R : Type} [Ring R]
  {A : DerivedCategory Ab.{1}} (P : CochainComplex (ModuleCat.{1} R) ℤ)
  (i : A ≅ DerivedCategory.Q.obj
    (((forget₂ (ModuleCat.{1} R) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))
variable (d : End A) (φ : End P)
  (hs : d ≫ i.hom = i.hom ≫ DerivedCategory.Q.map
    (((forget₂ (ModuleCat.{1} R) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map φ))
include hs

theorem WeilConjectures.CurveTrace.moduleModelNativeHomologyIso_naturality (q : ℤ) :
    (forget₂ (ModuleCat.{1} R) Ab.{1}).map (homologyMap φ q) ≫
        (moduleModelNativeHomologyIso P i q).hom =
      (moduleModelNativeHomologyIso P i q).hom ≫
        (DerivedCategory.homologyFunctor Ab.{1} q).map d := by sorry
