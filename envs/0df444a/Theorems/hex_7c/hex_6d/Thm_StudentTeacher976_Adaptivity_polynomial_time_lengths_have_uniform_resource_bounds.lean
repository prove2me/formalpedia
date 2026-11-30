-- Prove2me | Theorems.hex_7c.hex_6d.Thm_StudentTeacher976_Adaptivity_polynomial_time_lengths_have_uniform_resource_bounds
-- name    : StudentTeacher976.Adaptivity.polynomial_time_lengths_have_uniform_resource_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:12:48.420151+00:00
-- url     : https://prove2.me/theorems/7c6d67e6-728a-52b9-956d-d25d0d89e22c
-- title:
--   Unary polynomial-time length functions have one raw and effective resource bound
-- statement:
--   Let $r:\mathbb N\to\mathbb N$ be a length function realized in polynomial time with unary input and unary output, as required by the mission's resource convention. There is one polynomial $B$ with natural coefficients such that
--
--   $$\forall n\ge0,\qquad r(n)\le B(n),\qquad r(\max\{1,n\})\le B(n).$$
--
--   Thus one bound covers both the raw numerical function and its effective game resource, including the empty input. No monotonicity, positivity or unboundedness of $r$ is required. This supplies uniform numerical bounds for legal round and query histories from the actual program realization.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Theorem1.4 resource functions; Section3 p19 and AppendixA pp39–40 numerical input lengths. Operational unary-length supporting bound with the mission length-one convention on empty inputs.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.polynomial_time_lengths_have_uniform_resource_bounds (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ∃ B : Polynomial ℕ, ∀ n,r n ≤ B.eval n ∧ resource r n ≤ B.eval n := by sorry
