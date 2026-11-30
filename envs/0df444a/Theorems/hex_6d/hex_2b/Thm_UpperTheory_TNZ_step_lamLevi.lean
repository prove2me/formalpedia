-- Prove2me | Theorems.hex_6d.hex_2b.Thm_UpperTheory_TNZ_step_lamLevi
-- name    : UpperTheory.TNZ.step_lamLevi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:20.514736+00:00
-- url     : https://prove2.me/theorems/6d2b08f0-c523-5731-91f7-d9d593d7fd20
-- title:
--   TNZ: step lam Levi
-- statement:
--   The TNZ construction uses the step lam Levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamLevi.lean#L71-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamLevi.lean#L71-L91

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_dd.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open P_lamLevi

theorem UpperTheory.TNZ.step_lamLevi : LeviSubgroupRestriction := by sorry
