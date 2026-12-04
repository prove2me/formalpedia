-- Prove2me | Theorems.hex_99.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__abs_sum_le_21f458c9a8df
-- name    : P2M_LevelTowerAlt_Comparison__abs_sum_le_21f458c9a8df
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:47:50.512055+00:00
-- url     : https://prove2.me/theorems/99fa51bb-fd8b-5cb7-be4d-63194f10845c
-- title:
--   P2 M Level Tower Alt Comparison  abs sum le 21f458c9a8df: P2 M Level Tower Alt Comparison  abs sum le 21f458c9a8df
-- statement:
--   The P2 M Level Tower Alt Comparison  abs sum le 21f458c9a8df construction uses the P2 M Level Tower Alt Comparison  abs sum le 21f458c9a8df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoEpsT.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoEpsT.lean#L62-L67

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_c6.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvCEqZeroIffOfSameOrbit
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_6f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsoLineOnEquivalenceStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_99.hex_11.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoEpsT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.Build
open MvPolynomial (rename)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem P2M_LevelTowerAlt_Comparison__abs_sum_le_21f458c9a8df {σ : Type} [Fintype σ] (m : σ → ℤ) {u : σ → ℝ} {c : ℝ} (h : ∀ a, |u a| ≤ c) :
    |∑ a, (m a : ℝ) * u a| ≤ (∑ a, |(m a : ℝ)|) * c := by sorry

alias «LevelTowerAlt».«Comparison₂».«abs_sum_le» := P2M_LevelTowerAlt_Comparison__abs_sum_le_21f458c9a8df
