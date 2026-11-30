-- Prove2me | Theorems.hex_5b.hex_4e.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_torus_tr
-- name    : PositivityTheory.Xgn.TorusUniformizationContinuity.torus_tr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:03:45.417131+00:00
-- url     : https://prove2.me/theorems/5b4e9576-1b51-5842-adb6-0c773c517189
-- title:
--   Torus Uniformization Continuity: torus tr
-- statement:
--   The Torus Uniformization Continuity construction uses the torus tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationContinuous.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationContinuous.lean#L63-L78

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_b9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializes
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationContinuity
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.RootHt.ArchB GlobalTheory.CompanionTheory.Ar.RootHt.ArchC

theorem PositivityTheory.Xgn.TorusUniformizationContinuity.torus_tr {S : Scheme.{0}} {Xc : Type} [AddCommGroup Xc] {A B : Type} [CommRing A] [CommRing B]
    (g : A →+* B) {a : Sp A ⟶ S} {b : Sp B ⟶ S} (h : spMap g ≫ a = b)
    (M : LieModel (splitTorus S Xc) a (Xc →+ A)) (hM : IsCocharLie M)
    (M' : LieModel (splitTorus S Xc) b (Xc →+ B)) (hM' : IsCocharLie M') (δ : Xc →+ ℤ) :
    (M'.pt ((Int.castAddHom B).comp δ)).left = spMap (dualMap g) ≫ (M.pt ((Int.castAddHom A).comp δ)).left := by sorry
