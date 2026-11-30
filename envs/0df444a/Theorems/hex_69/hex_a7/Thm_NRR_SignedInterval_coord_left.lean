-- Prove2me | Theorems.hex_69.hex_a7.Thm_NRR_SignedInterval_coord_left
-- name    : NRR.SignedInterval.coord_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:45.771244+00:00
-- url     : https://prove2.me/theorems/69a7420b-ab20-4c25-a041-79c1e97fdd9c
-- title:
--   Signed Interval: coord left
-- statement:
--   The Signed Interval construction uses the coord left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L52-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L52-L52

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.coord_left : coord left = -1 := by sorry

attribute [defeq] NRR.SignedInterval.coord_left
