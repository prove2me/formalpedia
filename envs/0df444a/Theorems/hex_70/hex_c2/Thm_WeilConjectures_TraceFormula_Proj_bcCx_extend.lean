-- Prove2me | Theorems.hex_70.hex_c2.Thm_WeilConjectures_TraceFormula_Proj_bcCx_extend
-- name    : WeilConjectures.TraceFormula.Proj.bcCx_extend
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:01:04.212147+00:00
-- url     : https://prove2.me/theorems/70c2cb53-16cd-5aa5-8e4d-967893250789
-- title:
--   Base change of complexes and extension from N to Z
-- statement:
--   The base change map `bcCx` followed by the comparison of resolutions agrees, after the identifications `mExt₁` and `mExt₂`, with the extension to $\mathbb Z$ of `betaBC`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
set_option maxHeartbeats 800000

theorem WeilConjectures.TraceFormula.Proj.bcCx_extend :
    (bcCx h R.cochainComplex ≫ (cxPush f').map (ψZ (smallEtalePullback g') R R' ψ)) ≫
        mExt₂ R' =
      mExt₁ R ≫ HomologicalComplex.extendMap (betaBC h R R' ψ) ComplexShape.embeddingUpNat := by sorry
