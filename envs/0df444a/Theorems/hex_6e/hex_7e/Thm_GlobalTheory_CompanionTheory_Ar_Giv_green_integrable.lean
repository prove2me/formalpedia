-- Prove2me | Theorems.hex_6e.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_green_integrable
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.green_integrable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:42:10.899611+00:00
-- url     : https://prove2.me/theorems/6e7e3c3a-9c59-5b2a-b9ec-564965d7204a
-- title:
--   Giv: green integrable
-- statement:
--   The Giv construction uses the green integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L182-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L182-L210

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_7c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BdryIsAnalyticSubsetInteriorEmpty
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Definitions.hex_c4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSectionStatement
import Definitions.hex_ac.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSnc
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)

theorem GlobalTheory.CompanionTheory.Ar.Giv.green_integrable {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (L' : LocPot X) (v : X → X → ℂ)
    {r : ℕ} (m : Fin r → ℕ) (W : Fin r → Set X) (hL' : IsPotential A L') (hv : IsSection A L' v)
    (hsnc : IsSNC A L' v m W) (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i))
    (hψ : ∀ i, IsPsh A (Φ i)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (greenEp L' v ε) (maMeasure A Φ) ∧
      ∫ y, greenEp L' v ε y ∂maMeasure A Φ = mInt A Φ (greenEp L' v ε) := by sorry
