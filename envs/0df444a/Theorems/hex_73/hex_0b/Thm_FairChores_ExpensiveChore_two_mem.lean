-- Prove2me | Theorems.hex_73.hex_0b.Thm_FairChores_ExpensiveChore_two_mem
-- name    : FairChores.ExpensiveChore.two_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:19:48.548216+00:00
-- url     : https://prove2.me/theorems/730bef43-a81e-46a7-bace-fba25408e8a9
-- title:
--   Expensive Chore: two mem
-- statement:
--   The Expensive Chore construction uses the two mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/ChoresExamples.lean#L59-L60
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/ChoresExamples.lean#L59-L60

import Mathlib
import Definitions.hex_3c.hex_f4.Def_RequestProject_ChoresModel
import Definitions.hex_43.hex_9f.Def_RequestProject_ChoresExamples
set_option autoImplicit true
open scoped BigOperators
open FairChores
open FairChores.ExpensiveChore

theorem FairChores.ExpensiveChore.two_mem : (2:ℝ) ∈ MMSset 3 cc pp := by sorry
