-- Prove2me | Theorems.hex_72.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_exists_local
-- name    : GlobalTheory.CompanionTheory.Ar.LieHomOk.exists_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:20:48.072434+00:00
-- url     : https://prove2.me/theorems/72557aca-620e-5391-ae0a-42dbf45ad648
-- title:
--   Lie Hom Ok: exists local
-- statement:
--   The Lie Hom Ok construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianHomLieExtends.lean#L183-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianHomLieExtends.lean#L183-L231

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_65.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorExtendsDvrStatement
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_63.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtends
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieHomOk

theorem GlobalTheory.CompanionTheory.Ar.LieHomOk.exists_local {O K : Type} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    (G G' : Over (Sp O)) [GrpObj G] [GrpObj G']
    (GK GK' : Over (Sp K)) [GrpObj GK] [GrpObj GK'] (φ : GK.left ⟶ G.left) (φ' : GK'.left ⟶ G'.left)
    (hG : IsSemiAbelian G) (hG' : IsSemiAbelian G')
    (h : IsGrpPullback GK G (spMap (algebraMap O K)) φ)
    (h' : IsGrpPullback GK' G' (spMap (algebraMap O K)) φ') (q : GK ⟶ GK') [IsMonHom q]
    (P : Ideal O) [P.IsMaximal] (c : Localization.AtPrime P →+* K)
    (hc : c.comp (algebraMap O _) = algebraMap O K)
    (t : epsAt (spMap (algebraMap O (Localization.AtPrime P)) ≫ 𝟙 _) ⟶ G)
    (ht : IsTanAt G _ t) (v : epsAt (𝟙 (Sp K)) ⟶ GK)
    (hv : v.left ≫ φ = spMap (dualMap c) ≫ t.left)
    (u : epsAt (spMap (algebraMap O K) ≫ 𝟙 _) ⟶ G') (hu : IsTanAt G' _ u)
    (huv : u.left = (v ≫ q).left ≫ φ') :
    ∃ w : epsAt (spMap (algebraMap O (Localization.AtPrime P)) ≫ 𝟙 _) ⟶ G', IsTanAt G' _ w ∧
      u.left = spMap (dualMap c) ≫ w.left := by sorry
