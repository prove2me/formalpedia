-- Prove2me | Theorems.hex_c5.hex_b5.Thm_Sublemma_MO_mo_333764
-- name    : Sublemma.MO.mo_333764
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:43:58.754944+00:00
-- url     : https://prove2.me/theorems/c5b5fd57-87be-5246-a1fd-f97ae95c0704
-- title:
--   Polynomial families of three cubes summing to one or two
-- statement:
--   For each $n\in\{1,2\}$, find $A,B,C\in\mathbb Z[X]$ with $\deg A>0$ and $A^3+B^3+C^3=n$.
-- source:
--   https://mathoverflow.net/questions/333764

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open Polynomial

namespace Sublemma.MO
theorem mo_333764 : ∀ n : ℕ, n = 1 ∨ n = 2 →
    ∃ A B C : ℤ[X], 0 < A.natDegree ∧ A ^ 3 + B ^ 3 + C ^ 3 = (n : ℤ[X]) := by sorry
end Sublemma.MO
