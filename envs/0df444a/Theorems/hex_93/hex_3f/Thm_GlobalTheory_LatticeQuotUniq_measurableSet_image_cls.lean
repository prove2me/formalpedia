-- Prove2me | Theorems.hex_93.hex_3f.Thm_GlobalTheory_LatticeQuotUniq_measurableSet_image_cls
-- name    : GlobalTheory.LatticeQuotUniq.measurableSet_image_cls
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:46.595818+00:00
-- url     : https://prove2.me/theorems/933f87e9-5321-465c-a5ae-a8ed074c19e0
-- title:
--   Lattice Quot Uniq: measurable Set image cls
-- statement:
--   The Lattice Quot Uniq construction uses the measurable Set image cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L82-L86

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

theorem GlobalTheory.LatticeQuotUniq.measurableSet_image_cls [MeasurableMul G] [Countable Γ] {A : Set G} (hA : MeasurableSet A) :
    MeasurableSet (cls Γ '' A) := by sorry
