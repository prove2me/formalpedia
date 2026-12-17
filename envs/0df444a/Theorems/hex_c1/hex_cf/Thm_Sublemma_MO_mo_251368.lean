-- Prove2me | Theorems.hex_c1.hex_cf.Thm_Sublemma_MO_mo_251368
-- name    : Sublemma.MO.mo_251368
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:30.146143+00:00
-- url     : https://prove2.me/theorems/c1cf8700-a2a1-5a24-8937-7fb803709a70
-- title:
--   MathOverflow 251368: convergence of sum z^(H_n) exactly for z < 1/e
-- statement:
--   # MathOverflow 251368: convergence of sum z^(H_n) exactly for z < 1/e
--
--   Source: https://mathoverflow.net/questions/251368
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   With the harmonic numbers H_n = sum_{j=1}^n 1/j, the question considers g(z) = sum_{n>=1} z^(H_n)
--   and states that it clearly converges only for z < 1/e. This file formalizes that convergence
--   claim for real z > 0 (with real powers): the series sum_{n>=1} z^(H_n) is summable iff z < exp(-1).
--   (Whether g is a known function is not formalized.)
-- source:
--   https://mathoverflow.net/questions/251368

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_251368 : ∀ z : ℝ, 0 < z →
    (Summable (fun n : ℕ => z ^ (((harmonic (n + 1) : ℚ)) : ℝ)) ↔ z < Real.exp (-1)) := by sorry
end Sublemma.MO
