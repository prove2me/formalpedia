-- Prove2me | Theorems.hex_78.hex_63.Thm_GlobalTheory_FlowProgrammeFacts_succ_mul_flowVal_le
-- name    : GlobalTheory.FlowProgrammeFacts.succ_mul_flowVal_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:04.418846+00:00
-- url     : https://prove2.me/theorems/7863e2f2-a3f4-5580-9da4-42cb397bebf0
-- title:
--   Flow Programme Facts: succ mul flow Val le
-- statement:
--   The Flow Programme Facts construction uses the succ mul flow Val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FlowProgrammeBoundsAndLowLevelOptimum.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FlowProgrammeBoundsAndLowLevelOptimum.lean#L13-L33

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulFlowValLe
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DropLevelsBasic
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IncomingBounds
open GlobalTheory GlobalTheory.FlowProgrammeFacts
variable {l d : ℕ} [NeZero d]

theorem GlobalTheory.FlowProgrammeFacts.succ_mul_flowVal_le (hl : 1 ≤ l) {D : ZMod d → ℝ} {x : ZMod d → ℕ → ℝ}
    (hx : IsFlow l d D x) : ((l : ℝ) + 1) * flowVal d x ≤ ∑ a, D a := by sorry
