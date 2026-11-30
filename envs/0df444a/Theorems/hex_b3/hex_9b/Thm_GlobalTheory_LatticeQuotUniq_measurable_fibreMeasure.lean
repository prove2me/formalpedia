-- Prove2me | Theorems.hex_b3.hex_9b.Thm_GlobalTheory_LatticeQuotUniq_measurable_fibreMeasure
-- name    : GlobalTheory.LatticeQuotUniq.measurable_fibreMeasure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:42.668036+00:00
-- url     : https://prove2.me/theorems/b39b8f70-4a21-4898-a553-7e232d9ecfb3
-- title:
--   Lattice Quot Uniq: measurable fibre Measure
-- statement:
--   The Lattice Quot Uniq construction uses the measurable fibre Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L30-L38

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

theorem GlobalTheory.LatticeQuotUniq.measurable_fibreMeasure [MeasurableMul G] [Countable Γ] : Measurable (fibreMeasure Γ) := by sorry
