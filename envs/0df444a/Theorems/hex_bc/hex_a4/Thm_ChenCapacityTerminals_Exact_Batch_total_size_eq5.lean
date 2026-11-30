-- Prove2me | Theorems.hex_bc.hex_a4.Thm_ChenCapacityTerminals_Exact_Batch_total_size_eq5
-- name    : ChenCapacityTerminals.Exact.Batch.total_size_eq5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:25.508023+00:00
-- url     : https://prove2.me/theorems/bca4892e-eac4-5946-8adc-eaa2dbdaa820
-- title:
--   Theorem 3.2, eq. (5): total flow size $M_D+3k(1+U/\eta)(1+\lceil\log_2 k\rceil)$
-- statement:
--   This is the total-size bound (5) of Theorem 3.2: the fixed-pair flow networks have total size
--   $$O\big(M_D+k(1+U/\eta)(1+\log k)\big).$$
--   The proof says: "The root call of this recursion is charged separately at $O(M_D+k)$ … The depth therefore costs at most $O(k)+2\sum_C(1+(U/\eta)|J_C|)=O(k(1+U/\eta))$ … There are at most $1+\lceil\log_2k\rceil$ depths. This proves (5)."
--
--   Let $k\ge1$ terminals be split recursively, with active list sizes $c_0=k$ and $c_{i+1}\le c_i-\lfloor c_i/2\rfloor$ whenever a split happens at depth $i<D$. Write $a=U/\eta\ge0$. At each depth $l$, the nonempty calls $C$ carry disjoint label lists, so
--   $$\sum_C|J_C|\le k\quad\text{and}\quad\#\{C\}\le k .$$
--   Suppose the root depth costs at most $M_D+k$, and every later depth costs at most
--   $$k+2\sum_C\big(1+a|J_C|\big).$$
--   Then $D\le\lceil\log_2k\rceil$, and the total cost over the depths $0,\dots,D$ is at most
--   $$M_D+3k(1+a)\big(1+\lceil\log_2k\rceil\big).$$
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Theorem 3.2, eq. (5), and the accounting paragraph of its proof ('The root call ... There are at most 1 + ceil(log2 k) depths. This proves (5).').

import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem total_size_eq5 (k : ℕ) (hk : 1 ≤ k) (MD a : ℝ) (ha : 0 ≤ a)
    -- depths 0..D of the recursion; c i is the active list size at depth i, halved at each split
    (D : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = k) (hsplit : ∀ i < D, 2 ≤ c i ∧ c (i + 1) ≤ c i - c i / 2)
    -- the nonempty calls at depth l, with their numbers of surviving labels j C
    {ι : Type} (calls : ℕ → Finset ι) (j : ι → ℕ)
    (hJ : ∀ l, (calls l).sum j ≤ k) (hC : ∀ l, (calls l).card ≤ k)
    -- flow-network size at each depth: the root call O(M_D + k), later depths
    -- k terminal arcs plus two instances of size 1 + (U/η) j_C per call
    (cost : ℕ → ℝ) (hcost0 : cost 0 ≤ MD + k)
    (hcost : ∀ l, 1 ≤ l → cost l ≤ k + 2 * (calls l).sum fun C => (1 + a * j C)) :
    -- total size (5): O(M_D + k (1 + U/η)(1 + log k))
    D ≤ Nat.clog 2 k ∧
    ((range (D + 1)).sum cost ≤ MD + 3 * k * (1 + a) * (1 + Nat.clog 2 k)) := by sorry

end ChenCapacityTerminals.Exact.Batch
