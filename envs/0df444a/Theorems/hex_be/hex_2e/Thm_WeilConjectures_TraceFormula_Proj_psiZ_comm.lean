-- Prove2me | Theorems.hex_be.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_psiZ_comm
-- name    : WeilConjectures.TraceFormula.Proj.psiZ_comm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:49.185176+00:00
-- url     : https://prove2.me/theorems/be2e9d39-b146-54b5-b4e0-48488633e66d
-- title:
--   Compatibility of a map of resolutions with the augmentations
-- statement:
--   The map of $\mathbb Z$-indexed resolutions $\psi_Z:G(R)\to R'$ commutes with the augmentations from $G(Y)$ and $G(Y)$'s image.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex DerivedCategory
universe w w' u u' v v'
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (G.obj Y))
  (ψ : (G.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : G.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
include hψ

theorem WeilConjectures.TraceFormula.Proj.psiZ_comm : (G.mapCochainComplexSingleFunctor 0).inv.app Y ≫
    (G.mapHomologicalComplex _).map R.ι' ≫ ψZ G R R' ψ = R'.ι' := by sorry
