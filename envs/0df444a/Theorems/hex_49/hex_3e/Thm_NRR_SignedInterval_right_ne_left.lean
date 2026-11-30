-- Prove2me | Theorems.hex_49.hex_3e.Thm_NRR_SignedInterval_right_ne_left
-- name    : NRR.SignedInterval.right_ne_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:39.405366+00:00
-- url     : https://prove2.me/theorems/493eebf2-58e0-5c88-8e5e-8e9d6bbe9b2b
-- title:
--   Signed Interval: right ne left
-- statement:
--   The Signed Interval construction uses the right ne left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L64-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L64-L65

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.right_ne_left : (right : SignedInterval) ≠ left := by sorry
