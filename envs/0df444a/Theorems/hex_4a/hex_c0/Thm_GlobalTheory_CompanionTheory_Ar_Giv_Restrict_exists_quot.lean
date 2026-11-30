-- Prove2me | Theorems.hex_4a.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_exists_quot
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Restrict.exists_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:24:09.676909+00:00
-- url     : https://prove2.me/theorems/4ac0ccde-8bb6-5522-84e9-8ba8670fc5df
-- title:
--   Restrict: exists quot
-- statement:
--   The Restrict construction uses the exists quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L75-L92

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.Restrict.exists_quot {e : ℕ} (A : FinHolAtlas e X) {ψ φ : OpenPartialHomeomorph X (Fin e → ℂ)}
    (hψ : IsCompatChart A ψ) (hφ : IsCompatChart A φ) {i j : Fin e}
    (h0 : ∀ y ∈ ψ.source ∩ φ.source, ψ y i = 0 → φ y j = 0) :
    ∃ G : (Fin e → ℂ) → ℂ, (∀ y ∈ ψ.source ∩ φ.source, AnalyticAt ℂ G (ψ y)) ∧
      ∀ y ∈ ψ.source ∩ φ.source, φ y j = ψ y i * G (ψ y) := by sorry
