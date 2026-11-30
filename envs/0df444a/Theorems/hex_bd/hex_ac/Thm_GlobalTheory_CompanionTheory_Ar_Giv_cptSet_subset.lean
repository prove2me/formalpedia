-- Prove2me | Theorems.hex_bd.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_subset
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cptSet_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:53.443446+00:00
-- url     : https://prove2.me/theorems/bdac7a65-e6e4-516b-84db-3471d7d5e4cb
-- title:
--   Giv: cpt Set subset
-- statement:
--   The Giv construction uses the cpt Set subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L90-L93

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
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
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.cptSet_subset (A : FinHolAtlas e X) (P : ChartPartition A) {K U : Set X} (hKU : K ⊆ U)
    (j : Fin A.n) : cptSet A P K j ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U := by sorry
