-- Prove2me | Theorems.hex_a2.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Unit_det_fromRows_mul_top
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Unit.det_fromRows_mul_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:46:58.676485+00:00
-- url     : https://prove2.me/theorems/a2d4131f-44c1-5ffd-a956-77ea43125f54
-- title:
--   Unit: det from Rows mul top
-- statement:
--   The Unit construction uses the det from Rows mul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitAnalyticFunction.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitAnalyticFunction.lean#L23-L29

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_68.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFramesAllStatement
import Definitions.hex_d0.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFramesTwoStatement
import Definitions.hex_78.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameTwoStatement
import Definitions.hex_73.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOneStatement
import Definitions.hex_0e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodEigenFrame
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_ac.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitAnalyticFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Unit
open Matrix
variable {p q : ℕ} {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.Unit.det_fromRows_mul_top (A : Matrix (Fin p) (Fin p) ℂ) (C : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ)
    (F : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ) :
    (Matrix.fromRows (A * C) F).det = A.det * (Matrix.fromRows C F).det := by sorry
