-- Prove2me | Theorems.hex_8a.hex_c0.Thm_Sublemma_MO_mo_194409
-- name    : Sublemma.MO.mo_194409
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:19.44265+00:00
-- url     : https://prove2.me/theorems/8ac0e6e9-7926-51da-a022-42f81bbbfc3d
-- title:
--   Polynomial expressions of roots of unity with integer norm
-- statement:
--   # Polynomial expressions of roots of unity with integer norm
--   A polynomial p(z) = a_(k-1) z^(k-1) + ... + a_1 z + 1 with 0/1 coefficients is called
--   k-magical if no root of p is a root of unity and |p(w)|^2 is a natural number for every
--   k-th root of unity w. The question states two examples: p(z) = z^3 + z + 1 is 7-magical
--   and p(z) = z^6 + z^5 + z^2 + 1 is 13-magical.
--   Formalized here: the integrality part of these two stated examples, namely that
--   |p(w)|^2 is a natural number for every 7-th root of unity w (for z^3 + z + 1) and for
--   every 13-th root of unity w (for z^6 + z^5 + z^2 + 1). The clause that no root of p is a
--   root of unity is not formalized, and neither is the question of for which k such
--   polynomials exist.
--
--   Source: https://mathoverflow.net/questions/194409
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/194409

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_194409 :
    (∀ w : ℂ, w ^ 7 = 1 → ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ)) ∧
    (∀ w : ℂ, w ^ 13 = 1 → ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ)) := by sorry
end Sublemma.MO
