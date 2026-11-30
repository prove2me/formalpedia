-- Prove2me | Theorems.hex_b6.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_spec_dual_fst
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.ArchB.spec_dual_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:05.825273+00:00
-- url     : https://prove2.me/theorems/b658be23-c613-5c7e-ae78-3d11d4ffb6d4
-- title:
--   Arch B: spec dual fst
-- statement:
--   The Arch B construction uses the spec dual fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricFrameProjectionAt.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricFrameProjectionAt.lean#L15-L22

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_64.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFrameProjectionStatement
import Definitions.hex_41.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetChangeOfBasisStatement
import Definitions.hex_65.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFrameProjectionAt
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
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchB

theorem GlobalTheory.CompanionTheory.Ar.RootHt.ArchB.spec_dual_fst {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom B B B).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (dualMap φ)) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom) := by sorry
