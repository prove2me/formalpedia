-- Prove2me | Theorems.hex_8a.hex_e6.Thm_Kyprianou_Ch10_Bridges_clock_kernel_add
-- name    : Kyprianou.Ch10.Bridges.clock_kernel_add
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:23:45.850579+00:00
-- url     : https://prove2.me/theorems/8ae69433-444e-56ac-8fa0-09ff8e7d4a64
-- title:
--   The extended nonnegative clock kernel factors over sums
-- statement:
--   Use the finite exponential addition identity and the zero-at-infinity convention. The bounded kernel is antitone in the lifetime.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.clock_kernel_add (q : Time) :
    (∀ a b : Mass, expNegMass q (a+b) = expNegMass q a * expNegMass q b) ∧
      Antitone (expNegMass q) ∧ (∀ a : Mass, expNegMass q a ≤ 1) := by sorry
