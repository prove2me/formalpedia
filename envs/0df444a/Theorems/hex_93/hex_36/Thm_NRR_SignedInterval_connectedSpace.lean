-- Prove2me | Theorems.hex_93.hex_36.Thm_NRR_SignedInterval_connectedSpace
-- name    : NRR.SignedInterval.connectedSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:59.631861+00:00
-- url     : https://prove2.me/theorems/9336dd7b-1b6e-5dca-8451-9a60f510c3e2
-- title:
--   Signed Interval: connected Space
-- statement:
--   The signed interval is a connected space.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L80-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L80-L80

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.connectedSpace : ConnectedSpace SignedInterval := by sorry
