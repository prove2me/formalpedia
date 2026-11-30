-- Prove2me | Theorems.hex_79.hex_4c.Thm_GlobalTheory_LatticeQuotUniq_preimage_image_cls
-- name    : GlobalTheory.LatticeQuotUniq.preimage_image_cls
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:35:15.295714+00:00
-- url     : https://prove2.me/theorems/794cd75f-e86e-40a1-8088-6c2026af52da
-- title:
--   Lattice Quot Uniq: preimage image cls
-- statement:
--   The Lattice Quot Uniq construction uses the preimage image cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/InvariantProbabilityLatticeQuotientUnique.lean#L71-L80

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

theorem GlobalTheory.LatticeQuotUniq.preimage_image_cls (A : Set G) :
    cls Γ ⁻¹' (cls Γ '' A) = ⋃ γ : Γ, (fun x => (γ : G) * x) ⁻¹' A := by sorry
