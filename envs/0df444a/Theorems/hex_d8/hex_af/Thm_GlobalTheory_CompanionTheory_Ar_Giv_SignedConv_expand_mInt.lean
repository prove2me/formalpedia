-- Prove2me | Theorems.hex_d8.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Giv_SignedConv_expand_mInt
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.SignedConv.expand_mInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:16:54.020724+00:00
-- url     : https://prove2.me/theorems/d8af84d7-ce76-5a28-97ed-acc847ff9a83
-- title:
--   Signed Conv: expand m Int
-- statement:
--   The Signed Conv construction uses the expand m Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SignedConvergenceStatementHolds.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SignedConvergenceStatementHolds.lean#L40-L50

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
import Theorems.hex_ca.hex_60.Thm_GlobalTheory_CompanionTheory_Metric_ExpandMInt_expand_mInt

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.SignedConv.expand_mInt {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (U : Set X) (P : Fin e → LocPot X) (f : Fin e → X → ℝ) (Θ : LocPot X)
    (g : X → ℝ) (hU : IsOpen U) (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Uᶜ) = 0)
    (hP : ∀ i, IsPotential A (P i)) (hΘ : IsPotential A Θ) (hf : ∀ i, A.SmoothOn U (f i))
    (hT : ∀ T : Finset (Fin e), MIntegrable A (fun i => (if i ∈ T then P i else LocPot.ofFun 0) +
      LocPot.ofFun (if i ∈ T then f i else 0) + Θ) g) :
    MIntegrable A (fun i => P i + LocPot.ofFun (f i)) g ∧
      mInt A (fun i => P i + LocPot.ofFun (f i)) g = ∑ T : Finset (Fin e), (-1 : ℝ) ^ (e - T.card) *
        mInt A (fun i => (if i ∈ T then P i else LocPot.ofFun 0) +
          LocPot.ofFun (if i ∈ T then f i else 0) + Θ) g := by sorry
