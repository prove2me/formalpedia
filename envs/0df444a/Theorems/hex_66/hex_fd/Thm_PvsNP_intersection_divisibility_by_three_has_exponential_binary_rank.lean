-- Prove2me | Theorems.hex_66.hex_fd.Thm_PvsNP_intersection_divisibility_by_three_has_exponential_binary_rank
-- name    : PvsNP.intersection_divisibility_by_three_has_exponential_binary_rank
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:20:44.354746+00:00
-- url     : https://prove2.me/theorems/66fda29a-4e44-55e7-9a09-45137f1ef01a
-- title:
--   The intersection-modulo-three predicate has exponential binary rank
-- statement:
--   Index rows and columns by subsets of a nonempty finite ground set. An entry is one when the intersection size is divisible by three and zero otherwise. Over the field with two elements the rank is at least 2^(m−1) for a ground set of size m.
-- source:
--   Subset-zeta diagonalization over the two-element field and parity of residue counts.

import Mathlib

theorem PvsNP.intersection_divisibility_by_three_has_exponential_binary_rank {Index : Type} [Fintype Index] [DecidableEq Index] (pivot : Index) :
    (2 : ℕ) ^ (Fintype.card Index - 1) ≤
      Matrix.rank (fun (a b : Finset Index) => if (a ∩ b).card % 3 = 0 then (1 : ZMod 2) else 0) := by sorry
