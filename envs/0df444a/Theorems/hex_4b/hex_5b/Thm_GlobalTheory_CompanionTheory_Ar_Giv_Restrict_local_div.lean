-- Prove2me | Theorems.hex_4b.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_local_div
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Restrict.local_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:24:05.006128+00:00
-- url     : https://prove2.me/theorems/4b5b8070-eae0-59ef-a3c0-1bf59af6350e
-- title:
--   Restrict: local div
-- statement:
--   The Restrict construction uses the local div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L241-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L241-L277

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.Restrict.local_div {e : ℕ} (A : FinHolAtlas e X) {ψ φ : OpenPartialHomeomorph X (Fin e → ℂ)}
    {i : Fin e} {a u u₂ h P : X → ℂ}
    (ha : ContinuousOn a (ψ.source ∩ φ.source))
    (hu : A.HoloOn ψ.source u) (hu0 : ∀ y ∈ ψ.source, u y ≠ 0)
    (hu₂ : A.HoloOn φ.source u₂) (hu₂0 : ∀ y ∈ φ.source, u₂ y ≠ 0)
    (hh : A.HoloOn (ψ.source ∩ φ.source) h) (hh0 : ∀ y ∈ ψ.source ∩ φ.source, h y ≠ 0)
    (hP : ContinuousOn P ψ.source)
    (he : ∀ y ∈ ψ.source ∩ φ.source, a y * (u₂ y * (h y * ψ y i)) = u y * (P y * ψ y i)) :
    ∃ t : X → ℂ, A.HoloOn (ψ.source ∩ φ.source) t ∧ (∀ y ∈ ψ.source ∩ φ.source, t y ≠ 0) ∧
      ∀ y ∈ ψ.source ∩ φ.source, a y = t y * P y := by sorry
