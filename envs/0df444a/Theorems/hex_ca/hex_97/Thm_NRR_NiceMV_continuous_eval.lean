-- Prove2me | Theorems.hex_ca.hex_97.Thm_NRR_NiceMV_continuous_eval
-- name    : NRR.NiceMV.continuous_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:12.733481+00:00
-- url     : https://prove2.me/theorems/ca978bba-89a1-5fdf-abaf-f6bd42de9c5f
-- title:
--   Nice MV: continuous eval
-- statement:
--   The Nice MV construction uses the continuous eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L41-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L41-L45

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.continuous_eval
    (φ : NiceMV X) :
    Continuous fun z : X × SignedInterval =>
      φ.eval z.1 z.2 := by sorry
