-- Prove2me | Theorems.hex_9c.hex_eb.Thm_Sublemma_MO_mo_234111
-- name    : Sublemma.MO.mo_234111
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:17.962483+00:00
-- url     : https://prove2.me/theorems/9cebb4ae-0db7-58e4-9e6e-47cf34736a10
-- title:
--   Eliminating a variable from a two-variable linear recurrence
-- statement:
--   # Eliminating a variable from a two-variable linear recurrence
--
--   Source: https://mathoverflow.net/questions/234111
--   Credit: @zarnab222-dev
--
--   This states the range n + 2 <= 16 of the assertion of the source. The source defines
--   a(n,k) = 2 a(n,k-1) + (k+1) a(n-1,k+1) - k a(n-1,k) - a(n,k-2) + a(n-1,k-1) with
--   a(0,0) = 1, a(0,k) = 0 for k >= 1 and a(n,0) = a(n-1,1), and asserts that the sequence a(n,0)
--   satisfies the recurrence a(n+1) = (2n+1) a(n) + a(n-1) with a(0) = 1 and a(1) = 0.
--   Conventions: the bivariate recurrence is used for n >= 1 and k >= 1, with a(n,-1) = 0 (the
--   term a(n,k-2) is absent for k = 1); values are integers. Here `row p` is row n of the table
--   when p is row n - 1, and `a n k` is a(n,k). Stated: a(0,0) = 1, a(1,0) = 0, and the recurrence
--   a(m+2,0) = (2(m+1)+1) a(m+1,0) + a(m,0) for all m < 15.
-- source:
--   https://mathoverflow.net/questions/234111

import Mathlib
import Definitions.hex_ee.hex_42.Def_Sublemma_Rem_mo_234111

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_234111 : a 0 0 = 1 ∧ a 1 0 = 0 ∧
    ∀ m < 15, a (m + 2) 0 = (2 * ((m : ℤ) + 1) + 1) * a (m + 1) 0 + a m 0 := by sorry
end Sublemma.MO
