-- Prove2me | Theorems.hex_5b.hex_c4.Thm_GlobalTheory_SympUnivGroup_group_action
-- name    : GlobalTheory.SympUnivGroup.group_action
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:19:26.817945+00:00
-- url     : https://prove2.me/theorems/5bc4c926-be25-57b0-8b3a-5760b7b2f488
-- title:
--   Symp Univ Group: group action
-- statement:
--   The Symp Univ Group construction uses the group action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L230-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L230-L253

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}

theorem GlobalTheory.SympUnivGroup.group_action : ∀ g : ℕ, (∀ P ∈ cov (siegel g) g, actU 1 P = P) ∧
    (∀ γ γ' : Sp g, ∀ P ∈ cov (siegel g) g, actU (γ * γ') P = actU γ (actU γ' P)) := by sorry
