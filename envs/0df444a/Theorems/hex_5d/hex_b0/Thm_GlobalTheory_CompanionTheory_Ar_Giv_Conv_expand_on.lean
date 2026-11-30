-- Prove2me | Theorems.hex_5d.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Conv_expand_on
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Conv.expand_on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:15:43.964944+00:00
-- url     : https://prove2.me/theorems/5db0ca0f-be2c-592c-a936-be896b2a82f1
-- title:
--   Conv: expand on
-- statement:
--   The Conv construction uses the expand on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedIntegralTendstoOffDivisor.lean#L114-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedIntegralTendstoOffDivisor.lean#L114-L144

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_85.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBoundStatement
import Definitions.hex_dd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralRegularizedConvergenceStatement
import Definitions.hex_c2.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Conv
open GroundTheory.Heights₂.Heights.AnalyticLimit (TailLogBound tail)

theorem GlobalTheory.CompanionTheory.Ar.Giv.Conv.expand_on {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Yo : Set X)
    (hYo : IsOpen Yo) (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Yoᶜ) = 0)
    (P : Fin e → LocPot X) (f : Fin e → X → ℝ) (Θ : LocPot X) (hP : ∀ i, IsPotential A (P i))
    (hΘ : IsPotential A Θ) (hf : ∀ i, A.SmoothOn Yo (f i)) (j : Fin A.n)
    (K : Set (Fin e → ℂ)) (hKm : MeasurableSet K) (hKt : K ⊆ (A.chart j).target)
    (w : (Fin e → ℂ) → ℝ)
    (hI : ∀ T : Finset (Fin e), IntegrableOn (fun y => w y * locDens A (fun i =>
      (if i ∈ T then P i else LocPot.ofFun 0) + LocPot.ofFun (if i ∈ T then f i else 0) + Θ) j y) K) :
    IntegrableOn (fun y => w y * locDens A (fun i => P i + LocPot.ofFun (f i)) j y) K ∧
      ∫ y in K, w y * locDens A (fun i => P i + LocPot.ofFun (f i)) j y =
        ∑ T : Finset (Fin e), (-1 : ℝ) ^ (e - T.card) * ∫ y in K, w y * locDens A (fun i =>
          (if i ∈ T then P i else LocPot.ofFun 0) + LocPot.ofFun (if i ∈ T then f i else 0) + Θ) j y := by sorry
