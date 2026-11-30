-- Prove2me | Theorems.hex_a0.hex_d8.Thm_NRR_SignedInterval_coord_right
-- name    : NRR.SignedInterval.coord_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:49:44.529954+00:00
-- url     : https://prove2.me/theorems/a0d8f76f-516c-57f7-a889-ecb610bd3ec9
-- title:
--   Signed Interval: coord right
-- statement:
--   The Signed Interval construction uses the coord right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L54-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L54-L54

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.coord_right : coord right = 1 := by sorry

attribute [defeq] NRR.SignedInterval.coord_right
