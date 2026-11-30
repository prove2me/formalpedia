-- Prove2me | Theorems.hex_c3.hex_da.Thm_GlobalTheory_T_integral_of_trace_integral_unramified
-- name    : GlobalTheory.T.integral_of_trace_integral_unramified
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:29:38.671257+00:00
-- url     : https://prove2.me/theorems/c3da5d86-cc56-4a58-8cc0-3858b618b72c
-- title:
--   T: integral of trace integral unramified
-- statement:
--   The T construction uses the integral of trace integral unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfTraceIntegralUnramifiedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfTraceIntegralUnramifiedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfTraceIntegralUnramified
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_61.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfTraceIntegralUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_of_trace_integral_unramified : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ w : E, (∀ a : E, IsIntegral ℤ a → IsIntegral ℤ (w * a + cc (w * a))) → IsIntegral ℤ w := by sorry
