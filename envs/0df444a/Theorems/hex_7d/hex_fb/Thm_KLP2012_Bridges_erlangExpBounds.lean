-- Prove2me | Theorems.hex_7d.hex_fb.Thm_KLP2012_Bridges_erlangExpBounds
-- name    : KLP2012.Bridges.erlangExpBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:59:01.380781+00:00
-- url     : https://prove2.me/theorems/7dfb94c4-bf06-50c4-9233-f9b5415df4ea
-- title:
--   Rational exponential bounds for the Erlang-2 example
-- statement:
--   Use a twelve-term Taylor sum and its rigorous remainder bound, with scaling and powering, to bound all six needed exponential endpoints.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open scoped BigOperators
noncomputable section

theorem KLP2012.Bridges.erlangExpBounds :
    ((7154/1000000:ℝ) ≤ Real.exp (-(494/100)) ∧ Real.exp (-(49397/10000)) ≤ 7158/1000000)
    ∧ ((1489/1000:ℝ) ≤ Real.exp (3983/10000) ∧ Real.exp (3985/10000) ≤ 149/100)
    ∧ (Real.exp (-(6259/1000)) ≤ 192/100000)
    ∧ ((9844/10000:ℝ) ≤ Real.exp (-(157/10000)))  := by sorry
