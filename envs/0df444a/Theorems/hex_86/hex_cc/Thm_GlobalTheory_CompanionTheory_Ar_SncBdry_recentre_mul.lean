-- Prove2me | Theorems.hex_86.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_SncBdry_recentre_mul
-- name    : GlobalTheory.CompanionTheory.Ar.SncBdry.recentre_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:10:29.470601+00:00
-- url     : https://prove2.me/theorems/86ccbf5e-b498-5cd7-899b-31a3c132f92a
-- title:
--   Snc Bdry: recentre mul
-- statement:
--   The Snc Bdry construction uses the recentre mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncChartHodgeComponentLocal.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncChartHodgeComponentLocal.lean#L60-L63

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_a6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_68.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartLocalNormalFormStatement
import Definitions.hex_81.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicCoordsOfGenericPointStatement
import Definitions.hex_03.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscOverNumberFieldRingStatement
import Definitions.hex_a7.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryDiscMapEmbeddingFixedStatement
import Definitions.hex_9a.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpenStatement
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscInAffineOpenStatement
import Definitions.hex_6e.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapTangentCoordinatesStatement
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_88.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartHodgeComponentLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBdry

theorem GlobalTheory.CompanionTheory.Ar.SncBdry.recentre_mul {n : ℕ} (t₀ : Fin n → ℂ) (ρ₀ ρ₁ : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → ℂ) :
    HodgeMetric.recentre t₀ (ρ₀ * ρ₁) π u = HodgeMetric.recentre t₀ ρ₀ π ((ρ₁ : ℂ) • u) := by sorry
