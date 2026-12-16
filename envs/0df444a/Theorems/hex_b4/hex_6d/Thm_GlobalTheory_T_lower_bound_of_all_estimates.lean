-- Prove2me | Theorems.hex_b4.hex_6d.Thm_GlobalTheory_T_lower_bound_of_all_estimates
-- name    : GlobalTheory.T.lower_bound_of_all_estimates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:37:56.843478+00:00
-- url     : https://prove2.me/theorems/b46d379f-61ce-5fab-9af7-a6f1b2f0ae67
-- title:
--   T: lower bound of all estimates
-- statement:
--   The T construction uses the lower bound of all estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundOfAllEstimatesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundOfAllEstimatesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundOfAllEstimates
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_bd.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundOfAllEstimatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lower_bound_of_all_estimates : Size → LowDef → DeepEx → DeepGood → Ring → Maps → Rk → Gmin → Flat → ULow → Low := by sorry
