-- Prove2me | Theorems.hex_da.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_LieSections_extends_of_tr
-- name    : GlobalTheory.CompanionTheory.Ar.LieSections.extends_of_tr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:39:26.587137+00:00
-- url     : https://prove2.me/theorems/da363ab2-ffe9-5c77-8b9c-1edb0ae4a5ee
-- title:
--   Lie Sections: extends of tr
-- statement:
--   The Lie Sections construction uses the extends of tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalLieModelExtends.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalLieModelExtends.lean#L27-L36

import Mathlib
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_ce.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtends
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSections
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.LieVB
variable {X : Scheme.{0}} {G : Over X} [GrpObj G]

theorem GlobalTheory.CompanionTheory.Ar.LieSections.extends_of_tr {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
    (M : LieModel G ξ E) {R : Type} [CommRing R] {x : Sp R ⟶ X} {F : Type} [AddCommGroup F] [Module R F]
    (MR : LieModel G x F) (q : Cpt ξ) (ψ : R →+* X.presheaf.stalk q.1) (hψ : spMap ψ ≫ x = X.fromSpecStalk q.1)
    (j : F → E) (hj : ∀ e, (M.pt (j e)).left = spMap (dualMap ((genMap ξ q).comp ψ)) ≫ (MR.pt e).left) (e : F)
    (v : epsAt (R := X.presheaf.stalk q.1) (X.fromSpecStalk q.1) ⟶ G)
    (hv : v.left = spMap (dualMap ψ) ≫ (MR.pt e).left) : M.Extends q (j e) v := by sorry
