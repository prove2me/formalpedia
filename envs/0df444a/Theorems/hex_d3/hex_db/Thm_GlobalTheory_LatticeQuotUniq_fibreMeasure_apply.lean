-- Prove2me | Theorems.hex_d3.hex_db.Thm_GlobalTheory_LatticeQuotUniq_fibreMeasure_apply
-- name    : GlobalTheory.LatticeQuotUniq.fibreMeasure_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:35:03.151669+00:00
-- url     : https://prove2.me/theorems/d3db4ae0-0806-4ebe-8983-acb172b78b5d
-- title:
--   Lattice Quot Uniq: fibre Measure apply
-- statement:
--   The Lattice Quot Uniq construction uses the fibre Measure apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L24-L28

import Mathlib
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InvariantProbabilityLatticeQuotientUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Topology ENNReal
open GlobalTheory GlobalTheory.LatticeQuotUniq
open GlobalTheory.AutQuotCheck
variable {G : Type} [Group G] [MeasurableSpace G] (Γ : Subgroup G)

theorem GlobalTheory.LatticeQuotUniq.fibreMeasure_apply (g : G) {A : Set G} (hA : MeasurableSet A) :
    fibreMeasure Γ (cls Γ g) A = ∑' γ : Γ, A.indicator (1 : G → ℝ≥0∞) ((γ : G) * g) := by sorry
