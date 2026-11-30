-- Prove2me | Theorems.hex_a4.hex_cb.Thm_FirstPassageLinearTransport_two_pow_lt_three_pow_timeoutOddThreshold_succ
-- name    : FirstPassageLinearTransport.two_pow_lt_three_pow_timeoutOddThreshold_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:40:32.256334+00:00
-- url     : https://prove2.me/theorems/a4cbe428-e69d-44fb-83eb-d8d21a43884a
-- title:
--   First Passage Linear Transport: two pow lt three pow timeout Odd Threshold succ
-- statement:
--   The First Passage Linear Transport construction uses the two pow lt three pow timeout Odd Threshold succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutDensity.lean#L495-L497
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutDensity.lean#L495-L497

import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
import Definitions.hex_7d.hex_01.Def_FirstPassageLinearTransport_FiniteBallot
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section

theorem FirstPassageLinearTransport.two_pow_lt_three_pow_timeoutOddThreshold_succ (q : ℕ) :
    2 ^ q < 3 ^ (timeoutOddThreshold q + 1) := by sorry
