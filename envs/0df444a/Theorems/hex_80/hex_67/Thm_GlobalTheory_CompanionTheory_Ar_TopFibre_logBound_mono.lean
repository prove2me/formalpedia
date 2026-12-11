-- Prove2me | Theorems.hex_80.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_TopFibre_logBound_mono
-- name    : GlobalTheory.CompanionTheory.Ar.TopFibre.logBound_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:07:49.92912+00:00
-- url     : https://prove2.me/theorems/80676efc-15b3-5b9e-9a63-d8b387af6268
-- title:
--   Top Fibre: log Bound mono
-- statement:
--   The Top Fibre construction uses the log Bound mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootModelFlagHeight.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootModelFlagHeight.lean#L71-L76

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_6e.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHermitianBundleStatement
import Definitions.hex_b5.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricFlagDegreeStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_7c.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsOrthogonalLieMetricStatement
import Definitions.hex_da.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldPointIntegralModelStatement
import Definitions.hex_1f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormulaStatement
import Definitions.hex_01.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLieMetricBoundStatement
import Definitions.hex_97.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TopFibre

theorem GlobalTheory.CompanionTheory.Ar.TopFibre.logBound_mono {C C' t : ℝ} (h0 : 0 ≤ C) (h : C ≤ C') (ht : 0 ≤ t) :
    C * Real.log (2 + C + t) + C ≤ C' * Real.log (2 + C' + t) + C' := by sorry
