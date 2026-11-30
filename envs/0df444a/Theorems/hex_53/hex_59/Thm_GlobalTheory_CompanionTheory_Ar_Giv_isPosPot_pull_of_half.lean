-- Prove2me | Theorems.hex_53.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPosPot_pull_of_half
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.isPosPot_pull_of_half
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:42:10.519608+00:00
-- url     : https://prove2.me/theorems/53590a8c-4cba-5fe8-96e7-6fe342abf112
-- title:
--   Giv: is Pos Pot pull of half
-- statement:
--   The Giv construction uses the is Pos Pot pull of half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L216-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L216-L237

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.isPosPot_pull_of_half {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {A : FinHolAtlas e X} {A' : FinHolAtlas e' X'} {h : X' → X} (hh : HoloMap A' A h)
    (Θ P : LocPot X) (hΘ : IsPotential A Θ) (hP : IsPotential A P)
    (hΘ' : IsPosPot A' (Θ.pullback h hh.1)) (hsub : ∀ x, P.U x ⊆ Θ.U x)
    (hpsh : IsPsh A (P + Θ.rsmul (-(1 / 2)))) : IsPosPot A' (P.pullback h hh.1) := by sorry
