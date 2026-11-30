-- Prove2me | Theorems.hex_b1.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_LineGenerator_exists__Multi_eq_smul_156834d29bc6
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_LineGenerator_exists__Multi_eq_smul_156834d29bc6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:58.184957+00:00
-- url     : https://prove2.me/theorems/b184357e-0de6-565d-9a9d-f93b78d5f6c0
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Line Generator exists  Multi eq smul 156834d29bc6: P2 M Global Theory Companion Theory Ar Flat Line Generator exists  Multi eq smul 156834d29bc6
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Line Generator exists  Multi eq smul 156834d29bc6 construction uses the P2 M Global Theory Companion Theory Ar Flat Line Generator exists  Multi eq smul 156834d29bc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PairFramesOnSet.lean#L18-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PairFramesOnSet.lean#L18-L51

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_c7.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairFramesOnSet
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LineGenerator

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_LineGenerator_exists__Multi_eq_smul_156834d29bc6 {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ}
    {v b : Fin r → E} (h : ∀ i, v i ∈ Submodule.span Ω (Set.range b)) :
    ∃ α : Ω, exteriorPower.ιMulti Ω r v = α • exteriorPower.ιMulti Ω r b := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«LineGenerator».«exists_ιMulti_eq_smul» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_LineGenerator_exists__Multi_eq_smul_156834d29bc6
