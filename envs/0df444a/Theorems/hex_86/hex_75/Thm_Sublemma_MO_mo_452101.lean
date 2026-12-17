-- Prove2me | Theorems.hex_86.hex_75.Thm_Sublemma_MO_mo_452101
-- name    : Sublemma.MO.mo_452101
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:49.094485+00:00
-- url     : https://prove2.me/theorems/8675c6b8-9763-56ef-9c7a-c4d069a7ef78
-- title:
--   Convergence of the series `∑_{i ≥ 1} 1/(x^i - y^i)`
-- statement:
--   # Convergence of the series `∑_{i ≥ 1} 1/(x^i - y^i)`
--   The question asks for a closed formula for `∑_{i=1}^∞ 1/(x^i - y^i)` (with `|x| > 1`, `|y| > 1`)
--   and argues that the series is absolutely convergent, using the bound
--   `|x^i - y^i| ≥ ||x|^i - |y|^i|` together with `||x| - |y|| ≠ 0`.
--   This file formalizes exactly that convergence claim for complex `x, y` with `|x| > 1`,
--   `|y| > 1` and `|x| ≠ |y|` (the hypothesis the argument in the question uses; for `|x| = |y|`
--   some terms can have zero denominators): the series `∑_{i ≥ 1} 1/(x^i - y^i)` is summable
--   (indexed from `i = 1`) and absolutely summable. It does not address the closed formula.
--
--   Source: https://mathoverflow.net/questions/452101
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/452101

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_452101 : ∀ x y : ℂ, 1 < ‖x‖ → 1 < ‖y‖ → ‖x‖ ≠ ‖y‖ →
    Summable (fun i : ℕ => 1 / (x ^ (i + 1) - y ^ (i + 1))) ∧
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by sorry
end Sublemma.MO
