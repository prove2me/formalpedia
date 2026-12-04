-- Prove2me | Theorems.hex_99.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_FlDegC_step
-- name    : GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke.FlDegC.step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:37:39.498644+00:00
-- url     : https://prove2.me/theorems/99da2695-16d6-5b9b-aa27-41e074fedd4e
-- title:
--   Fl Deg C: step
-- statement:
--   The Fl Deg C construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IntegralPointHeights/NegativeIntegralPoints/FlDegFree.lean#L240-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IntegralPointHeights/NegativeIntegralPoints/FlDegFree.lean#L240-L311

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_ca.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightPolynomialWeightFormStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ec.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverDegreeOneRealisationStatement
import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyArithmeticStatement
import Definitions.hex_45.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyModelBaseMetricStatement
import Definitions.hex_93.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataUniformisedStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformisedDegreePolynomialAntisymmetricStatement
import Definitions.hex_c1.hex_bd.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFlAn
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_1e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphFactor
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_9e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainArithVarietyStatement
import Definitions.hex_86.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquationsStatement
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOneStatement
import Definitions.hex_ee.hex_43.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainUnitLogIntegralStatement
import Definitions.hex_92.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SymmetricFormPolynomialCoeffStatement
import Definitions.hex_19.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightMapInjectiveStatement
import Definitions.hex_a2.hex_69.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightGapDeltaEqAntisymmetricStatement
import Definitions.hex_24.hex_09.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoCoeffGapDeltaOneStatement
import Definitions.hex_1f.hex_64.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoFactorialProductEqStatement
import Definitions.hex_8b.hex_50.Def_Development_WeilBound_CoreStatements_IntegralPointHeights_NegativeIntegralPoints_FlDegFree
import Theorems.hex_8d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_step
import Theorems.hex_8f.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_step_77fe98b2628b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke.FlDegC
open GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} {K : Type}

theorem GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke.FlDegC.step (hIn : PB.Inputs) (II : IntersectionSystem) (hII : IsFullIntersectionSystem II) [Fintype K] [DecidableEq K]
    (j : K → FlBlock Ψ N) (hj : IsChain j) (k₀ : K) (hmax : ∀ k, ((j k).2 : ℕ) ≤ (j k₀).2) (hne : ∃ k, k ≠ k₀)
    (e₀ : ℕ) (w₀ : Fin e₀ → {k // k ≠ k₀}) (r : ℕ) (he : e₀ = cellDim (dropJ j k₀)) (hr : r = N - 1 - ((j k₀).2 : ℕ)) :
    ptsIntegral (PPart j) (pot (Fin.append (fun i => unitLine j (w₀ i).1) (fun _ : Fin r => unitLine j k₀)))
        (fun _ => 1) =
      ptsIntegral (PPart (dropJ j k₀)) (pot fun i => unitLine (dropJ j k₀) (w₀ i)) (fun _ => 1) := by sorry
