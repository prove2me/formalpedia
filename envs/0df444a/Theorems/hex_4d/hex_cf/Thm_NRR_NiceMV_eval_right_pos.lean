-- Prove2me | Theorems.hex_4d.hex_cf.Thm_NRR_NiceMV_eval_right_pos
-- name    : NRR.NiceMV.eval_right_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:12.246918+00:00
-- url     : https://prove2.me/theorems/4dcfdec9-b91d-5606-89a3-beedd091a075
-- title:
--   Nice MV: eval right pos
-- statement:
--   The Nice MV construction uses the eval right pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L62-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L62-L65

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.eval_right_pos
    (φ : NiceMV X) (x : X) :
    0 < φ.eval x SignedInterval.right := by sorry
