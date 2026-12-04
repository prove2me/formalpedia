-- Prove2me | Theorems.hex_7e.hex_ab.Thm_LefebvreLemmas_alg_commute_diagonal_distinct_is_diagonal
-- name    : LefebvreLemmas.alg_commute_diagonal_distinct_is_diagonal
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.011489+00:00
-- url     : https://prove2.me/theorems/7eab1a35-9bf4-5ff5-8235-6c966482a4d0
-- title:
--   Commute diagonal distinct is diagonal
-- statement:
--   Let $K$ be a field and $D = \operatorname{diag}(d_1, \dots, d_n)$ with pairwise distinct $d_i$. Every matrix
--   $A$ commuting with $D$ is diagonal. (Comparing $(i,j)$ entries of $AD = DA$ gives $(d_j - d_i)a_{ij} = 0$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise on the centralizer of a diagonal matrix).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_commute_diagonal_distinct_is_diagonal {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (d : n → K)
    (hd : Function.Injective d) (A : Matrix n n K)
    (h : A * Matrix.diagonal d = Matrix.diagonal d * A) :
    A = Matrix.diagonal (fun i => A i i) := by sorry
end LefebvreLemmas
