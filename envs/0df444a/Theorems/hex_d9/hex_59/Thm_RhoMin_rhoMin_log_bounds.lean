-- Prove2me | Theorems.hex_d9.hex_59.Thm_RhoMin_rhoMin_log_bounds
-- name    : RhoMin.rhoMin_log_bounds
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:50:57.152074+00:00
-- url     : https://prove2.me/theorems/d9599673-1add-4aee-9d64-8500b72baedc
-- title:
--   $\lceil \log_2(n+1) \rceil \le \rho_{\min}(n) \le 14 \log_2 n$
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   Let $\rho_{\min}(n) = \min_{\sigma \in S_n} \rho(\sigma)$. For every integer $n \ge 2$,
--
--   $$
--   \lceil \log_2 (n+1) \rceil \;\le\; \rho_{\min}(n) \;\le\; 14 \log_2 n .
--   $$
--
--   This is the main theorem of the paper: the longest properly coloured path that is guaranteed in the union of two Hamiltonian paths on $n$ vertices has order $\log n$.
--
--   **Formalization Note** The left side is the natural number `Nat.clog 2 (n + 1)`, the smallest $k$ with $n + 1 \le 2^k$. The right inequality is stated in the real numbers, with $\rho_{\min}(n)$ cast to $\mathbb R$ and $\log_2 n$ as `Real.logb 2 n`.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 2, Theorem 1.2 (displayed inequality)

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Inv
open RhoMin

theorem RhoMin.rhoMin_log_bounds (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n + 1) ≤ rhoMin n ∧ (rhoMin n : ℝ) ≤ 14 * Real.logb 2 n := by sorry
