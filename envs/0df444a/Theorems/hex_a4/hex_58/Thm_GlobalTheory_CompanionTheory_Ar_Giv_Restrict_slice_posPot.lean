-- Prove2me | Theorems.hex_a4.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_slice_posPot
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Restrict.slice_posPot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:06.474464+00:00
-- url     : https://prove2.me/theorems/a4583426-f303-58f8-aec4-f558c3eba8ca
-- title:
--   Restrict: slice pos Pot
-- statement:
--   The Restrict construction uses the slice pos Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L167-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L167-L221

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.Restrict.slice_posPot {e : ℕ} (A : FinHolAtlas (e + 1) X) (S : Set X) (B : FinHolAtlas e S)
    (hB : HoloMap B A Subtype.val)
    (hch : ∀ j, ∃ (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (i : Fin (e + 1))
        (hS : ∀ y ∈ ψ.source, y ∈ S ↔ ψ y i = 0) (w : S),
        IsCompatChart A ψ ∧ B.chart j = sliceChart ψ i S hS w)
    (Θ : LocPot X) (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ) :
    IsPosPot B (Θ.pullback Subtype.val hB.1) := by sorry
