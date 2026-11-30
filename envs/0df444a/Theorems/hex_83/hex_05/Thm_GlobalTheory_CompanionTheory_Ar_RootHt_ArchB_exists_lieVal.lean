-- Prove2me | Theorems.hex_83.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_exists_lieVal
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.ArchB.exists_lieVal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:18:14.492479+00:00
-- url     : https://prove2.me/theorems/8305704b-f9c4-5cf6-ab88-18bd1ed0e1c8
-- title:
--   Arch B: exists lie Val
-- statement:
--   The Arch B construction uses the exists lie Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HermitianLineMetricBound.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HermitianLineMetricBound.lean#L26-L32

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_da.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupRelDimGenericStatement
import Definitions.hex_de.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularSectionsOpenNeighbourhoodStatement
import Definitions.hex_e9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoordsStatement
import Definitions.hex_e8.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionContinuousAtStatement
import Definitions.hex_2c.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsNeighbourhoodInOpenStatement
import Definitions.hex_64.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFrameProjectionStatement
import Definitions.hex_f7.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFrameProjectionAtStatement
import Definitions.hex_1e.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtGenIndependentChoiceStatement
import Definitions.hex_01.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformBoundOnClosedConeStatement
import Definitions.hex_82.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianLineMetricBound
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchB

theorem GlobalTheory.CompanionTheory.Ar.RootHt.ArchB.exists_lieVal {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G] [IsCommMonObj G]
    [Smooth G.hom] {Li : Type} [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (hξ : IsCptGen ξ)
    (z : Sp ℂ ⟶ X) (hz : genPt ξ ⤳ centre z) {e : Li} (he : e ∈ M.lat ⟨centre z, hz⟩) :
    ∃ v : epsAt z ⟶ G, M.ValAt z e v := by sorry
