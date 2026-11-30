-- Prove2me | Theorems.hex_63.hex_fc.Thm_NRR_NiceMV_continuous_eval_left
-- name    : NRR.NiceMV.continuous_eval_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:54:38.088135+00:00
-- url     : https://prove2.me/theorems/63fcbdda-0f66-5514-86fe-2a94ed084477
-- title:
--   Nice MV: continuous eval left
-- statement:
--   The Nice MV construction uses the continuous eval left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L47-L50
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L47-L50

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.continuous_eval_left
    (φ : NiceMV X) :
    Continuous fun x : X => φ.eval x SignedInterval.left := by sorry
