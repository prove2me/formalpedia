-- Prove2me | Theorems.hex_cc.hex_9c.Thm_Cmp6_acris_log_teichmuller_epsilon
-- name    : Cmp6.acris_log_teichmuller_epsilon
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:18:27.535654+00:00
-- url     : https://prove2.me/theorems/cc9c5083-19fc-5120-9e90-99e9a4ae1153
-- title:
--   Cmp6: acris log teichmuller epsilon
-- statement:
--   The Cmp6 construction uses the acris log teichmuller epsilon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/TeichmullerLogarithm/LogEps.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/TeichmullerLogarithm/LogEps.lean#L13-L14

import Mathlib
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
import Definitions.hex_c4.hex_7a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PrimitiveEpsilon_UntiltEpsilonEqOne
import Definitions.hex_62.hex_9a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_LogEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.acris_log_teichmuller_epsilon : cA l (Reformulated.AutPerF.Acris.logTeich (eps0 l)) = Formalism.Per6.tA l := by sorry
