-- Prove2me | Theorems.hex_92.hex_b0.Thm_mo_239175_v2
-- name    : mo_239175_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-18T13:42:02.711592+00:00
-- url     : https://prove2.me/theorems/92b07c95-e57a-5350-9955-dc65256fbe7b
-- title:
--   mo:239175
-- statement:
--   Lean 4.33.1 formalization of mo:239175.
-- source:
--   mo-239175

import Mathlib
open Polynomial

theorem mo_239175_v2 : ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) =
        (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X + 1)) ∧
    ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 4 + X ^ 2 + 1) * (X + 1)) ∧
    ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 3 + 1) * (X ^ 2 + X + 1)) ∧
    ((X ^ 4 + X ^ 2 + 1 : ℕ[X]) ≠ X ^ 3 + 1) := by sorry
