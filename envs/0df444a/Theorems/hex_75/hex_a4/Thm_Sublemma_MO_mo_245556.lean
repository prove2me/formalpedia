-- Prove2me | Theorems.hex_75.hex_a4.Thm_Sublemma_MO_mo_245556
-- name    : Sublemma.MO.mo_245556
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:20.762127+00:00
-- url     : https://prove2.me/theorems/75a47701-c253-54b0-87cf-3594fe2827ae
-- title:
--   Another generalized Lehmer-Euler conjecture
-- statement:
--   # Another generalized Lehmer-Euler conjecture
--   Lehmer's conjecture says there is no composite n with phi(n) dividing n - 1. The
--   question asks about the generalization where phi(n) divides a * (n - 1) for an integer a.
--   This formalizes only the finite computation for the first small multipliers a = 1, 2, 3 and
--   composite n in the range 2 <= n <= 300: the composite solutions are none for a = 1,
--   exactly 4 and 6 for a = 2, and exactly 9, 21, 65 for a = 3.
--
--   Source: https://mathoverflow.net/questions/245556
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/245556

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_245556 :
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 1 * (n - 1)) = ∅) ∧
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 2 * (n - 1)) = {4, 6}) ∧
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 3 * (n - 1)) = {9, 21, 65}) := by sorry
end Sublemma.MO
