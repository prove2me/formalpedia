-- Prove2me | Theorems.hex_53.hex_3f.Thm_Sublemma_MO_mo_266525
-- name    : Sublemma.MO.mo_266525
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:44.161967+00:00
-- url     : https://prove2.me/theorems/533f2239-6577-5e54-ad74-0f05b68d32e6
-- title:
--   Partial sums of the hydrogen-atom Gamma-ratio series
-- statement:
--   # Partial sums of the hydrogen-atom Gamma-ratio series
--
--   For `n ≥ 1` let `a n = (1/(n + 1/2)) * (Γ(n) / Γ(n + 1/2))^2`. The question
--   recalls (for the previous series) the recurrence `4 n² a_n = 4 (n-1)² a_{n-1} + a_n`
--   and the resulting closed form of the partial sums `s_n = ∑_{i=1}^n a_i = 4 n² a_n - 3 a_1`
--   with `a_1 = 8/(3π)`, so that `s_n = 4 n² a_n - 8/π`.
--
--   What is formalized: exactly these two facts, namely the recurrence (stated as
--   `4 (n+1)² a_{n+1} = 4 n² a_n + a_{n+1}` for all `n ≥ 1`) and the closed form
--   `∑_{i=1}^n a_i = 4 n² a_n - 8/π` for all `n ≥ 1`. What is NOT formalized: the limit
--   `s = 4 - 8/π` (which needs `n² a_n → 1`) and the actual question, the sum of the
--   new series `∑ (n - 1/2)/n * (Γ(n)/Γ(n + 1/2))^4`, which is left open.
--
--   Source: https://mathoverflow.net/questions/266525
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/266525

import Mathlib
import Definitions.hex_bc.hex_4c.Def_Sublemma_Rem_mo_266525

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_266525 :
    (∀ n : ℕ, 1 ≤ n → 4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.Icc 1 n, a i = 4 * (n : ℝ) ^ 2 * a n - 8 / Real.pi) := by sorry
end Sublemma.MO
