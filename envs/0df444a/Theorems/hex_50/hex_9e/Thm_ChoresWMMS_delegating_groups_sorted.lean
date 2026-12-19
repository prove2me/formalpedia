-- Prove2me | Theorems.hex_50.hex_9e.Thm_ChoresWMMS_delegating_groups_sorted
-- name    : ChoresWMMS.delegating_groups_sorted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:06:43.117377+00:00
-- url     : https://prove2.me/theorems/509e0c6a-f827-5e94-b397-11213c68d3ca
-- title:
--   Delegating set $N^*$: nonempty, $r_1<\dots<r_t$, $r_j\in[1,k]$
-- statement:
--   This records the structure of the delegating set $N^*$ built in Section 4.1 (p. 10).
--
--   The construction starts from $N^*=\{a_1\}$ and, for $i=2,\dots,k$, (2) adds $a_i$ if $f_i>\max_{j\in N^*}f_j$, then (3) removes every $a_x\in N^*$ for which some $a_y\in N^*$ with $x<y$ has $d_x\ge d_y$. Afterwards the paper sorts the agents in ascending order and names them $N^*=\{a_{r_1},\dots,a_{r_t}\}$.
--
--   For arbitrary integer sequences $d=(d_i)$ and $f=(f_i)$ and any number of groups $k\ge1$, the list $D=[r_1,\dots,r_t]$ produced by this routine satisfies:
--
--   1. $D$ is nonempty, so $t\ge1$;
--   2. $D$ is strictly increasing, $r_1<r_2<\cdots<r_t$, so no sorting step is needed;
--   3. every index lies in range, $1\le r_j\le k$.
--
--   Parts 2 and 3 justify writing the delegating agents as $a_{r_1},\dots,a_{r_t}$ with $r_1<\dots<r_t$ in $\{1,\dots,k\}$, which Claims 4–8 and Lemma 1 use throughout.
--
--   **Formalization Note** `delegatingGroups d f K` folds the step `delegStep` over $i=2,\dots,K$ starting from the list `[1]`; group indices are natural numbers. The statement holds for all functions `d f : ℕ → ℕ`, not only for $d_i$ = `lastExpensive` and $f_i$ = `exitOfGroup`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.1, p. 10: 'Initializing N* = {a1}, i = 1, repeat the following procedure until i = k: ... 2. If f_i > max_{j in N*} f_j, set N* <- N* u {i}; 3. For all i, j in N*, i < j, if d_i >= d_j, set N* <- N* \ {i}. After the set N* is finalized by the above routine, we sort the agents in ascending order and name them as N* = {a_{r1}, ..., a_{rt}}.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem delegating_groups_sorted (d f : ℕ → ℕ) (K : ℕ) (hK : 1 ≤ K) :
    let D := ChoresWMMS.delegatingGroups d f K
    D ≠ [] ∧ D.Pairwise (· < ·) ∧ ∀ x ∈ D, 1 ≤ x ∧ x ≤ K := by sorry

end ChoresWMMS
