-- Prove2me | Theorems.hex_d4.hex_84.Thm_Sublemma_MO_mo_408581
-- name    : Sublemma.MO.mo_408581
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:59.555571+00:00
-- url     : https://prove2.me/theorems/d4844c36-09b6-58ba-9f46-e38dd0913552
-- title:
--   A determinant formula for the plane-partition product r_k(x)
-- statement:
--   # A determinant formula for the plane-partition product r_k(x)
--
--   For k >= 1 let r_k(x) = prod_{j=1}^k ((x+j)/j)^(min(j, k-j)). The question states that
--   by direct computation
--   r_k(x) = det ( binom(x + floor(k/2) + i + j, floor(k/2) + j) )_{i,j = 0}^{floor((k-1)/2)}.
--
--   This formalizes the finite special cases of that stated determinant identity with
--   1 <= k <= 7 and x = 0, ..., 8 (x a natural number, everything computed in the rationals).
--   The combinatorial interpretation asked for in the question is not formalized.
--
--   Source: https://mathoverflow.net/questions/408581
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/408581

import Mathlib
import Definitions.hex_f5.hex_88.Def_Sublemma_Rem_mo_408581

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_408581 : ∀ k x : ℕ, 1 ≤ k → k ≤ 7 → x ≤ 8 → r k x = D k x := by sorry
end Sublemma.MO
