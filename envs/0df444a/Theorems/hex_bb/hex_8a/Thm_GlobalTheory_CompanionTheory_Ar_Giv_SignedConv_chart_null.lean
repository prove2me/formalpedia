-- Prove2me | Theorems.hex_bb.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_SignedConv_chart_null
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.SignedConv.chart_null
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:16:53.331931+00:00
-- url     : https://prove2.me/theorems/bb8a89ba-114b-5a22-8c6e-894c5f0bfa23
-- title:
--   Signed Conv: chart null
-- statement:
--   The Signed Conv construction uses the chart null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SignedConvergenceStatementHolds.lean#L81-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SignedConvergenceStatementHolds.lean#L81-L96

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_76.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHoldsStatement
import Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
import Definitions.hex_69.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSetStatement
import Definitions.hex_47.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ZeroWeightRegularFamilyStatement
import Definitions.hex_66.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyEventuallySmoothPshStatement
import Definitions.hex_c3.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshAddPshPotentialOnOpenStatement
import Definitions.hex_db.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExpandMIntStatement
import Definitions.hex_8e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.SignedConv

theorem GlobalTheory.CompanionTheory.Ar.Giv.SignedConv.chart_null {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X)
    (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ) (W : Fin n → Set X) (hS : IsSection A L s)
    (hSNC : IsSNC A L s m W) (j : Fin A.n) :
    volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (bdry s)ᶜᶜ) = 0 := by sorry
