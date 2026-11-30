-- Prove2me | Theorems.hex_8b.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Giv_levi_rsmul_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.levi_rsmul_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:44:38.995832+00:00
-- url     : https://prove2.me/theorems/8b92d510-0172-4ce7-b450-453d1ba7a84c
-- title:
--   Giv: levi rsmul eq
-- statement:
--   The Giv construction uses the levi rsmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L24-L29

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
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.levi_rsmul_eq (A : FinHolAtlas e X) (Θ : LocPot X) (hΘ : IsPotential A Θ) (c : ℝ) (x : X)
    (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target)
    (h : (A.chart j).symm y ∈ Θ.U x) (w : Fin e → ℂ) :
    levi ((Θ.rsmul c).φ x ∘ (A.chart j).symm) y w = c * levi (Θ.φ x ∘ (A.chart j).symm) y w := by sorry
