-- Prove2me | Theorems.hex_8f.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_pt_zero
-- name    : GlobalTheory.CompanionTheory.Ar.JetMain.pt_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:40:33.407361+00:00
-- url     : https://prove2.me/theorems/8f8d0232-6e5c-552f-9fd3-f520a1fd5361
-- title:
--   Jet Main: pt zero
-- statement:
--   The Jet Main construction uses the pt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralJetBasis.lean#L220-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralJetBasis.lean#L220-L231

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_29.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationHolUnifTangentStatement
import Definitions.hex_69.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IteratedDerivativeFactorStatement
import Definitions.hex_05.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionRatioOverlapStatement
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4d.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralJetBasis
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.InvDer
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.JetMain
open Filter

theorem GlobalTheory.CompanionTheory.Ar.JetMain.pt_zero {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
    (a : ArchFrame P z g) : a.pt 0 = z ≫ (eSec G : S ⟶ G.left) := by sorry
