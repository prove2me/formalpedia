-- Prove2me | Theorems.hex_d3.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_coord_of_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Restrict.coord_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:24:08.742954+00:00
-- url     : https://prove2.me/theorems/d3fbdc48-c35f-5a26-8924-6cb01b0068bb
-- title:
--   Restrict: coord of mem
-- statement:
--   The Restrict construction uses the coord of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L223-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L223-L239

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.Restrict.coord_of_mem {e r : ℕ} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)}
    {σ : Fin r → Option (Fin e)} {W : Fin r → Set X}
    (hW : ∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0}) (k : Fin r)
    {x : X} (hx : x ∈ W k) (hxs : x ∈ ψ.source) :
    ∃ i, σ k = some i ∧ ∀ y ∈ ψ.source, y ∈ W k ↔ ψ y i = 0 := by sorry
