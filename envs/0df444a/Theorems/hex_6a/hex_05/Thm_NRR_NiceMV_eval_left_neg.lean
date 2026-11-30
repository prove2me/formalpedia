-- Prove2me | Theorems.hex_6a.hex_05.Thm_NRR_NiceMV_eval_left_neg
-- name    : NRR.NiceMV.eval_left_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:50:54.922695+00:00
-- url     : https://prove2.me/theorems/6a05eef1-b8c6-5693-bf7d-e83ad59f39c5
-- title:
--   Nice MV: eval left neg
-- statement:
--   The Nice MV construction uses the eval left neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L57-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L57-L60

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.eval_left_neg
    (φ : NiceMV X) (x : X) :
    φ.eval x SignedInterval.left < 0 := by sorry
