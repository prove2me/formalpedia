-- Prove2me | Theorems.hex_49.hex_8b.Thm_LefebvreLemmas_alg_commutator_eq_self_trace_pow_zero
-- name    : LefebvreLemmas.alg_commutator_eq_self_trace_pow_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:04.968941+00:00
-- url     : https://prove2.me/theorems/498b2cbf-476f-5f4f-83bd-9c0dd37b83db
-- title:
--   Commutator eq self trace pow zero
-- statement:
--   Let $K$ be a field of characteristic $0$ and $A, B \in M_n(K)$ with $AB - BA = A$. Then
--   $\operatorname{tr}(A^k) = 0$ for every $k \ge 1$ (hence $A$ is nilpotent). (By induction $A^kB - BA^k = kA^k$; take traces.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical exercise; the trace step in the proof of Jacobson's lemma that [A,B] is nilpotent when it commutes with A).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_commutator_eq_self_trace_pow_zero {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) (h : A * B - B * A = A) (k : ℕ) (hk : 1 ≤ k) : (A ^ k).trace = 0 := by sorry
end LefebvreLemmas
