-- Prove2me | Theorems.hex_d8.hex_1c.Thm_FirstPassageLinearTransport_orbit_timeout_lt_three_pow_succ
-- name    : FirstPassageLinearTransport.orbit_timeout_lt_three_pow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:38:47.950745+00:00
-- url     : https://prove2.me/theorems/d81c8278-7a60-4afd-8c1a-617f1221ee33
-- title:
--   First Passage Linear Transport: orbit timeout lt three pow succ
-- statement:
--   Every shell source lies below the pure multiplicative envelope with one
--   extra factor of `3` at its shell timeout.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutCore.lean#L131-L148
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutCore.lean#L131-L148

import Definitions.hex_be.hex_57.Def_FirstPassageLinearTransport_MovingLowParameters
import Definitions.hex_91.hex_fa.Def_FirstPassageLinearTransport_SharpEntropyBarrier
import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Topology

theorem FirstPassageLinearTransport.orbit_timeout_lt_three_pow_succ {m x : ℕ}
    (hx : x ∈ dyadicShell m) :
    orbit m x < 3 ^ (oddCount x m + 1) := by sorry
