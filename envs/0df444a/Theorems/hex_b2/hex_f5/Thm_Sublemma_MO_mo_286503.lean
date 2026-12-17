-- Prove2me | Theorems.hex_b2.hex_f5.Thm_Sublemma_MO_mo_286503
-- name    : Sublemma.MO.mo_286503
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:31.415807+00:00
-- url     : https://prove2.me/theorems/b2f5508b-3c7f-5013-abd4-0565393dcf1c
-- title:
--   Sublemma.MO.mo_286503
-- statement:
--   Partial result. The question asks, for a finite extension k of F(x) and a valuation on k
--   trivial on F, how the elements of k are characterized as series inside the completion K
--   (for instance K = E((x)) in the unramified case). It recalls the base case k = F(x) as
--   well known: a Laurent series lies in F(x) iff its coefficients satisfy a recurrence relation.
--   The Lean statement proves exactly this base case: a Laurent series f over a field F is the
--   expansion of a rational function iff there is a nonzero polynomial q whose coefficients give
--   a linear recurrence satisfied by the coefficients of f from some index N on.
--
--   Source: https://mathoverflow.net/questions/286503
-- source:
--   https://mathoverflow.net/questions/286503

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_286503 : ∀ (F : Type*) [Field F] (f : LaurentSeries F),
    (∃ r : RatFunc F, (r : LaurentSeries F) = f) ↔
    ∃ q : Polynomial F, q ≠ 0 ∧ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∑ i ∈ q.support, q.coeff i * f.coeff (n - (i : ℤ)) = 0 := by sorry
end Sublemma.MO
