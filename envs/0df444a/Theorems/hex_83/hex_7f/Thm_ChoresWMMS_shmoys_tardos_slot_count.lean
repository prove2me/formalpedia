-- Prove2me | Theorems.hex_83.hex_7f.Thm_ChoresWMMS_shmoys_tardos_slot_count
-- name    : ChoresWMMS.shmoys_tardos_slot_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:35:13.931002+00:00
-- url     : https://prove2.me/theorems/837fb93e-8e1e-5049-a402-5d52ad41c11f
-- title:
--   Shmoys–Tardos slots: $m\le\sum_i\lceil\sum_j x_{ij}\rceil\le m+n$
-- statement:
--   Size of the Shmoys–Tardos slot graph used in the rounding step of Appendix A.2.
--
--   Let $x\in\mathbb R^{n\times m}$ be a fractional assignment of $m$ items to $n$ agents: $x_{ij}\ge0$ and $\sum_{i=1}^n x_{ij}=1$ for every item $j$. The Shmoys–Tardos rounding gives agent $i$ exactly $k_i=\big\lceil\sum_{j}x_{ij}\big\rceil$ slots. The total number of slots satisfies
--   $$
--   m\ \le\ \sum_{i=1}^{n}\Big\lceil\sum_{j=1}^{m}x_{ij}\Big\rceil\ \le\ m+n .
--   $$
--
--   The lower bound says there are enough slots to match every item. The upper bound says the bipartite item–slot graph on which the rounding computes a matching has at most $m+n$ slot vertices, so it has polynomial size.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): 'we can apply standard rounding techniques [29]'; [29] Shmoys & Tardos, An approximation algorithm for the generalized assignment problem, Math. Program. 62:461-474, 1993 (slot construction).

import Mathlib

namespace ChoresWMMS

open Finset

theorem shmoys_tardos_slot_count {n m : ℕ} (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hx1 : ∀ j, ∑ i, x i j = 1) :
    m ≤ ∑ i, ⌈∑ j, x i j⌉₊ ∧ ∑ i, ⌈∑ j, x i j⌉₊ ≤ m + n := by sorry

end ChoresWMMS
