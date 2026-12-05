-- Prove2me | Theorems.hex_69.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_higherDirectImageBaseChange_zero
-- name    : WeilConjectures.TraceFormula.Proj.higherDirectImageBaseChange_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:35.315208+00:00
-- url     : https://prove2.me/theorems/692e8a34-558c-5c3e-8dba-7f52bdf4c672
-- title:
--   Base change in degree zero
-- statement:
--   In degree 0 the base change map $g^*R^0f_*F\to R^0f'_*g'^*F$ is, through $R^0f_*\cong f_*$, the base change map $g^*f_*F\to f'_*g'^*F$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
omit R R' ψ

theorem WeilConjectures.TraceFormula.Proj.higherDirectImageBaseChange_zero :
    higherDirectImageBaseChange h 0 F ≫
        (higherDirectImageZeroIso f').hom.app ((smallEtalePullback g').obj F) =
      (smallEtalePullback g).map ((higherDirectImageZeroIso f).hom.app F) ≫ (bcMap h).app F := by sorry
