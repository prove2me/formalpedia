-- Prove2me | Theorems.hex_4c.hex_b8.Thm_ChenCapacityTerminals_Exact_bisection_depth
-- name    : ChenCapacityTerminals.Exact.bisection_depth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:56:37.715968+00:00
-- url     : https://prove2.me/theorems/4cb8a54e-a616-4e65-b328-7dff3300ab05
-- title:
--   Bisection recursion has at most $\lceil\log_2 k\rceil$ splitting depths
-- statement:
--   This is the depth count in the proof of Theorem 3.2 (conditioned terminal batching).
--
--   The recursion splits a list of $c\ge 2$ active terminals into two halves of sizes $\lfloor c/2\rfloor$ and $\lceil c/2\rceil$ and recurses only on terminals that survive, so along any root-to-node path the active counts $c_0=k, c_1, c_2,\dots$ satisfy
--   $$c_i\ge 2\quad\text{and}\quad c_{i+1}\le c_i-\lfloor c_i/2\rfloor=\lceil c_i/2\rceil$$
--   for every step $i<d$. The statement is that such a path has length
--   $$d\le\lceil\log_2 k\rceil .$$
--   Hence the recursion has at most $1+\lceil\log_2 k\rceil$ depths. This bounds the number of depths in the per-depth charge $O(k(1+U/\eta))$, giving the total size bound $O(M_D+k(1+U/\eta)(1+\log k))$ of Theorem 3.2.
--
--   **Formalization Note** $\lceil\log_2 k\rceil$ is `Nat.clog 2 k`, and the counts along the path form a sequence `c : ℕ → ℕ`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'There are at most 1 + ⌈log2 k⌉ depths. This proves (5).'

import Mathlib

set_option autoImplicit false

theorem ChenCapacityTerminals.Exact.bisection_depth (k d : ℕ) (c : ℕ → ℕ) (h0 : c 0 = k)
    (hstep : ∀ i < d, 2 ≤ c i ∧ c (i + 1) ≤ c i - c i / 2) :
    d ≤ Nat.clog 2 k := by sorry
