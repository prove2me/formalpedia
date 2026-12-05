-- Prove2me | Theorems.hex_d3.hex_76.Thm_WeilConjectures_TraceFormula_Proj_bijective_resGabberAffine_of_bc
-- name    : WeilConjectures.TraceFormula.Proj.bijective_resGabberAffine_of_bc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:52.430212+00:00
-- url     : https://prove2.me/theorems/d3767794-fbe0-5ad6-ac99-091f26e0c485
-- title:
--   Restriction is bijective when base change holds
-- statement:
--   If the base change maps $g^*R^qf_*F\to R^qf'_*g'^*F$ are isomorphisms for all $q$ and $Rf_*F$ is good for restriction along $g$, then restriction along $g'$ is bijective on $H^q$ of $F$ for all $q$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {Z Z' : Scheme.{0}} (i : Z' ⟶ Z)
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
include R' ψ hψ

theorem WeilConjectures.TraceFormula.Proj.bijective_resGabberAffine_of_bc (hbc : ∀ q, IsIso (higherDirectImageBaseChange h q F))
    (hX : ΦGood (res g) (VT (topEtale X)) (Q.obj ((cxPush f).obj R.cochainComplex))) (q : ℕ) :
    Function.Bijective (GabberAffine.res g' F q) := by sorry
