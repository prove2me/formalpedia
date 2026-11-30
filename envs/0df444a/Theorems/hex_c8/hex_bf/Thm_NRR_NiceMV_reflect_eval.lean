-- Prove2me | Theorems.hex_c8.hex_bf.Thm_NRR_NiceMV_reflect_eval
-- name    : NRR.NiceMV.reflect_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:55:06.134727+00:00
-- url     : https://prove2.me/theorems/c8bfca8c-c429-5e01-bdd3-102c646e1e2c
-- title:
--   Nice MV: reflect eval
-- statement:
--   The Nice MV construction uses the reflect eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L137-L140
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L137-L140

import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
set_option autoImplicit true
open NRR
open NRR.NiceMV
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem NRR.NiceMV.reflect_eval
    (φ : NiceMV X) (x : X) (t : SignedInterval) :
    φ.reflect.eval x t =
      -φ.eval x (SignedInterval.neg t) := by sorry

attribute [defeq] NRR.NiceMV.reflect_eval
