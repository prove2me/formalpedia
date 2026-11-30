-- Prove2me | Theorems.hex_96.hex_41.Thm_GlobalTheory_T_siegel_action_is_mul_action
-- name    : GlobalTheory.T.siegel_action_is_mul_action
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:48:09.820049+00:00
-- url     : https://prove2.me/theorems/9641b19d-48cb-5221-b429-5d2fe72dad33
-- title:
--   T: siegel action is mul action
-- statement:
--   The T construction uses the siegel action is mul action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulActionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulActionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulActionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_action_is_mul_action : ∀ g : ℕ, (∀ P ∈ cov (siegel g) g, actU 1 P = P) ∧ (∀ γ γ' : Sp g, ∀ P ∈ cov (siegel g) g, actU (γ * γ') P = actU γ (actU γ' P)) := by sorry
