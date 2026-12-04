-- Prove2me | Theorems.hex_a8.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallMean_weighted_mean
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BallMean.weighted_mean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T03:57:40.733148+00:00
-- url     : https://prove2.me/theorems/a86ab4eb-6221-5408-82f6-816d26157df5
-- title:
--   Ball Mean: weighted mean
-- statement:
--   The Ball Mean construction uses the weighted mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspWeightIntegrableOnFundamentalSet.lean#L21-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspWeightIntegrableOnFundamentalSet.lean#L21-L133

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionaryStatement
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FundamentalSetToFundamentalDomainStatement
import Definitions.hex_ef.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBoundStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
import Definitions.hex_12.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmFieldSmallIntegralBasisStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_54.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
open GroundTheory.Heights₂.Heights.LowerBound

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BallMean.weighted_mean {X : Type} [MeasurableSpace X] (m : Measure X) (S : Set X) (d U lam : X → ℝ) (f j' : ℕ) (vr rd : ℝ)
    (hd : Measurable d) (hdpos : ∀ x, 0 < d x)
    (h0 : ∫⁻ t in S, ENNReal.ofReal (d t) ∂m ≠ 0) (hT : ∫⁻ t in S, ENNReal.ofReal (d t) ∂m ≠ ⊤)
    (U_meas : Measurable U) (lam_meas : Measurable lam) (lam_pos : ∀ z, 0 < lam z) (U_nonneg : ∀ z, 0 ≤ U z)
    (U_le : ∀ z, U z ≤ f * j' * (2 * max 0 (Real.log (1 / lam z)) + Real.log (2 * f * j' * rd)))
    (hf : 1 ≤ f) (hj : 1 ≤ j') (hvr : 1 ≤ vr) (hrd : 1 ≤ rd)
    (mean : ∫⁻ t in S, ENNReal.ofReal (Real.log (vr ^ (-(1 / 2 : ℝ)) / lam t)) * ENNReal.ofReal (d t) ∂m ≤
      3 * ∫⁻ t in S, ENNReal.ofReal (d t) ∂m) :
    IntegrableOn d S m ∧ 0 < ∫ t in S, d t ∂m ∧ IntegrableOn (fun t => U t * d t) S m ∧
      ∫ t in S, U t * d t ∂m ≤
        f * j' * (6 + Real.log vr + Real.log (2 * f * j' * rd)) * ∫ t in S, d t ∂m := by sorry
