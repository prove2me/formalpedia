-- Prove2me | Theorems.hex_63.hex_e6.Thm_NRR_SignedInterval_continuous_coord
-- name    : NRR.SignedInterval.continuous_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:55.748649+00:00
-- url     : https://prove2.me/theorems/63e634cd-c6f9-5efa-8095-79fb080c5e63
-- title:
--   Signed Interval: continuous coord
-- statement:
--   The coordinate projection is continuous (it is the subtype coercion).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L68-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L68-L69

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.continuous_coord : Continuous (coord : SignedInterval → ℝ) := by sorry
