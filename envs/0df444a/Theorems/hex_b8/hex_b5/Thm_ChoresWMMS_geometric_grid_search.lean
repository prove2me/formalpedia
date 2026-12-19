-- Prove2me | Theorems.hex_b8.hex_b5.Thm_ChoresWMMS_geometric_grid_search
-- name    : ChoresWMMS.geometric_grid_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:37:52.587644+00:00
-- url     : https://prove2.me/theorems/b8b5df98-7e83-5b8f-b86b-e954c5a2ac85
-- title:
--   A grid point $L(1+\delta)^k$, $k\le\lceil (n-1)/\delta\rceil$, lies in $[W,(1+\delta)W]$
-- statement:
--   Polynomially many geometric guesses bracket a quantity known up to a factor $n$.
--
--   Let $n\in\mathbb N$, $\delta>0$ and $0\le L\le W\le nL$. Then there is an integer
--   $$
--   0\le k\le\Big\lceil\frac{n-1}{\delta}\Big\rceil
--   $$
--   such that the grid point $g=L(1+\delta)^k$ satisfies
--   $$
--   W\ \le\ g\ \le\ (1+\delta)\,W .
--   $$
--
--   Combined with the bracket $\frac{w_iv_i(M)}{\sum_kw_k}\le\mathrm{WMMS}_i\le n\,\frac{w_iv_i(M)}{\sum_kw_k}$ ([wmms_search_interval](p2m:theorem/fde2a6d0-f44a-5ab9-b0fa-f8885770d543)), this is the search skeleton of the dual-approximation PTAS used in Appendix A.2. Testing the polynomially many guesses $g$ with the $(1+\epsilon)$-relaxed decision procedure of Hochbaum–Shmoys, and taking the smallest accepted one, yields a $(1+\delta)(1+\epsilon)$-approximation of $\mathrm{WMMS}_i$ (equivalently of the minimum makespan).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): (1+eps)-approximation of WMMS_i via the PTAS of [21]; search over guesses in the dual approximation approach of Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988.

import Mathlib

namespace ChoresWMMS

theorem geometric_grid_search (n : ℕ) (L W δ : ℝ) (hL : 0 ≤ L) (hLW : L ≤ W) (hWn : W ≤ n * L) (hδ : 0 < δ) :
    ∃ k : ℕ, k ≤ ⌈((n : ℝ) - 1) / δ⌉₊ ∧ W ≤ L * (1 + δ) ^ k ∧ L * (1 + δ) ^ k ≤ (1 + δ) * W := by sorry

end ChoresWMMS
