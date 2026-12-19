-- Prove2me | Theorems.hex_6c.hex_51.Thm_ChoresWMMS_fractional_assignment_hall_rounding
-- name    : ChoresWMMS.fractional_assignment_hall_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:32:02.117061+00:00
-- url     : https://prove2.me/theorems/6c51df2a-6938-5032-8de8-60140a5c0fd7
-- title:
--   Fractional assignment $\Rightarrow$ integral $B$ on its support with $\le\lceil\sum_j x_{ij}\rceil$ items per agent
-- statement:
--   Integral rounding of a fractional assignment with at most $\lceil\text{fractional count}\rceil$ items per agent (the matching step of Shmoys–Tardos rounding).
--
--   Let $x\in\mathbb R^{n\times m}$ be a fractional assignment of $m$ items to $n$ agents: $x_{ij}\ge0$ and $\sum_{i}x_{ij}=1$ for every item $j$. Then there is an integral assignment $B:[m]\to[n]$ such that
--
--   1. every item goes to an agent that holds a positive fraction of it: $x_{B(j)\,j}>0$;
--   2. every agent $i$ receives at most
--   $$
--   \big|\{j : B(j)=i\}\big|\ \le\ \Big\lceil\sum_{j}x_{ij}\Big\rceil
--   $$
--   items.
--
--   In the rounding of Shmoys and Tardos used in Appendix A.2 ("standard rounding techniques [29]"), agent $i$ is split into $\lceil\sum_jx_{ij}\rceil$ slots and items are matched to slots. This lemma provides the integral matching: the fractional solution certifies Hall's condition. Property 1 keeps the support condition $x_{ij}>0\Rightarrow v_i(e_j)\le T_i$ intact, so every assigned item is individually cheap for its agent. See also [shmoys_tardos_slot_count](p2m:theorem/837fb93e-8e1e-5049-a402-5d52ad41c11f).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): 'we can apply standard rounding techniques [29]'; [29] Shmoys & Tardos, An approximation algorithm for the generalized assignment problem, Math. Program. 62:461-474, 1993 (slot graph and matching).

import Mathlib

namespace ChoresWMMS

open Finset

theorem fractional_assignment_hall_rounding {n m : ℕ} (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hx1 : ∀ j, ∑ i, x i j = 1) :
    ∃ B : Fin m → Fin n, (∀ j, 0 < x (B j) j) ∧
      ∀ i, (univ.filter (fun j => B j = i)).card ≤ ⌈∑ j, x i j⌉₊ := by sorry

end ChoresWMMS
