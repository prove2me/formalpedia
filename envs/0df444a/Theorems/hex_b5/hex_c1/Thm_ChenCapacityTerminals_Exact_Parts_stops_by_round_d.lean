-- Prove2me | Theorems.hex_b5.hex_c1.Thm_ChenCapacityTerminals_Exact_Parts_stops_by_round_d
-- name    : ChenCapacityTerminals.Exact.Parts.stops_by_round_d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:04.213048+00:00
-- url     : https://prove2.me/theorems/b5c12dd0-c346-5961-82b9-344a02ada62d
-- title:
--   Section 2.1: the part-forming rounds stop by round $d$
-- statement:
--   This is the round bound in Section 2.1 (forming parts from single-tail witnesses): the part-forming process stops by round $d$.
--
--   In each round, the strongly connected components of the witness digraph are merged. A round *fails* the stopping test when its condensation has more than $\lfloor n/d\rfloor$ source nodes formed by a genuine union in that round, and such a round therefore performs at least $\lfloor n/d\rfloor+1$ genuine unions. Each genuine union decreases the number of parts by at least one, so over the whole process there are at most $n-1$ genuine unions.
--
--   Formally, let $d\ge 1$ and let $u_i$ be the number of genuine unions in round $i$. Suppose the first $R$ rounds perform at most $n-1$ unions in total,
--   $$\sum_{i<R}u_i\le n-1 ,$$
--   and that every one of these rounds with index $i<d$ fails, that is, $u_i\ge\lfloor n/d\rfloor+1$. Then
--   $$R<d .$$
--   In other words, "if the first $d$ rounds all failed the test they would form more than $n$ genuine unions. Thus the algorithm stops by round $d$."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.1: 'There are at most n − 1 genuine unions ... If the first d rounds all failed the test they would form more than n genuine unions. Thus the algorithm stops by round d.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Parts

open Finset in
theorem stops_by_round_d (n d R : ℕ) (hd : 1 ≤ d) (u : ℕ → ℕ)
    (htotal : (range R).sum u ≤ n - 1)
    (hfail : ∀ i < R, i < d → n / d + 1 ≤ u i) : R < d := by sorry

end ChenCapacityTerminals.Exact.Parts
