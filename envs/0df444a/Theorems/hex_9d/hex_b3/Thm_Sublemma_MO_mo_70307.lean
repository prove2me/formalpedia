-- Prove2me | Theorems.hex_9d.hex_b3.Thm_Sublemma_MO_mo_70307
-- name    : Sublemma.MO.mo_70307
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:07.451296+00:00
-- url     : https://prove2.me/theorems/9db3bec9-e34d-5667-8937-bc78d4f90f95
-- title:
--   Jacobsthal function and its variant restricted to squares
-- statement:
--   # Jacobsthal function and its variant restricted to squares
--
--   `j n` is the smallest `m` such that among any `m` consecutive integers at least one is coprime
--   to `n`. `h n` is the smallest `m` such that for every square `a` the numbers `a+1, ..., a+m`
--   contain one coprime to `n` (the sequence in the question is read as `a+1, ..., a+m`).
--   The question asks for good upper estimates of `h`, remarking that clearly `h n ≤ j n`.
--   Formalized here: that remark for all `n ≥ 1`, together with the exact values `j 42 = 6` and
--   `h 42 = 4`, which show the inequality can be strict. The asymptotic estimates are not covered.
--
--   Source: https://mathoverflow.net/questions/70307
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/70307

import Mathlib
import Definitions.hex_f6.hex_32.Def_Sublemma_Rem_mo_70307

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_70307 : (∀ n : ℕ, 0 < n → jacSq n ≤ jac n) ∧ jac 42 = 6 ∧ jacSq 42 = 4 := by sorry
end Sublemma.MO
