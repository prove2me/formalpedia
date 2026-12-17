-- Prove2me | Theorems.hex_4d.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Plug_slope_alg
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.slope_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:54:12.355344+00:00
-- url     : https://prove2.me/theorems/4d82510e-43ac-579c-99a9-e7d245d28b4a
-- title:
--   Plug: slope alg
-- statement:
--   The Plug construction uses the slope alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FullIntersectionWeightBound.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FullIntersectionWeightBound.lean#L139-L143

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_5b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightThresholdLimitCoefficientsStatement
import Definitions.hex_21.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianLineShiftPropertiesStatement
import Definitions.hex_81.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ShiftHEqTensorConstLine
import Definitions.hex_6b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBoundStatement
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_4f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionWeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug

theorem GlobalTheory.CompanionTheory.Ar.Plug.slope_alg (I G q δ D t' : ℝ) (hG : G ≠ 0) (hq : q ≠ 0) (hδ : δ ≠ 0) (hD : D + 1 ≠ 0) (e : ℕ) :
    (I / ((D + 1) * G) / q * (G / q ^ e) + t' * (G / q ^ e)) / δ =
      (I + (D + 1) * (q * t') * G) / ((D + 1) * δ * q ^ (e + 1)) := by sorry
