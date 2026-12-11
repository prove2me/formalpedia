-- Prove2me | Theorems.hex_ca.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_CorrBdd_one_le_logSize
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.CorrBdd.one_le_logSize
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T21:17:43.837534+00:00
-- url     : https://prove2.me/theorems/cafc7787-ea60-59b3-95e4-f97cd1e594d6
-- title:
--   Corr Bdd: one le log Size
-- statement:
--   The Corr Bdd construction uses the one le log Size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionLimit.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionLimit.lean#L54-L55

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_03.hex_3b.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPhiNormSq
import Definitions.hex_27.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionPositive
import Definitions.hex_92.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionPositiveStatement
import Definitions.hex_6a.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCuspStatement
import Definitions.hex_fa.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshLogGrowthBoundedNearPunctureStatement
import Definitions.hex_60.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionLimit
import Theorems.hex_97.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_BdryModel_one_le_logSize
import Theorems.hex_99.hex_60.Thm_LevelTowerAlt_lower_centre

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.CorrBdd
open ReciprocityTheory.AnForm.A (IsPsh)
open _root_.Metric GlobalTheory.CompanionTheory.Ar.Cusp.CuspCorrespondence GlobalTheory.CompanionTheory.Ar.Cusp.CorrPsh
open LevelTowerAlt (lower_centre)
open GroundTheory.Heights₂.Heights.Regular (logCover expCover)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.CorrBdd.one_le_logSize {n : ℕ} (a : ℕ) (u : Fin n → ℂ) : 1 ≤ Flat.logSize a u := by sorry
