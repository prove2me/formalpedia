-- Prove2me | Theorems.hex_70.hex_46.Thm_CyclicForrelation_Even_collision_count_bound
-- name    : CyclicForrelation.Even.collision_count_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:57.64886+00:00
-- url     : https://prove2.me/theorems/70460315-a2d0-5cce-838a-c215760d4ef5
-- title:
--   Collision count $\sum_t M_t\le (q/m)^m$
-- statement:
--   Let $m\ge 2$, let $G=\mathbb F_2^n$, and let $L$ be a list of at most $q$ queries $(i,x)\in\{0,\dots,2m-1\}\times G$ to a $2m$-tuple of oracles. For shifts $t=(t_0,\dots,t_{m-2})\in G^{m-1}$ let $M_t$ be the number of locations $y\in G$ such that $(2m-1,y)\in L$ and $(2j+1,\,y+t_j)\in L$ for every $0\le j<m-1$. Then
--   $$\sum_{t\in G^{m-1}} M_t\le\Big(\frac qm\Big)^m .$$
--
--   Equivalently $\mathbb E_t[M_t]\le (q/m)^m/N^{m-1}$ for uniform shifts, which is the collision estimate (13) in the even-cycle nonadaptive lower bound: the sum equals $\prod_{j}|Q_{2j}|$ for the query sets $Q$ of the $m$ relevant oracles, and AM–GM bounds it.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 11, proof of Theorem 4, Eq. (13) (the expectation over the shifts, multiplied by $N^{m-1}$).

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- Eq. (13) of the proof of Theorem 4, summed over the shifts: for a fixed query list `L` of
length at most `q`, the number of pairs (shifts t, location y) with an `m`-way collision
(y queried at the final oracle and y + t_j queried at the j-th mask oracle for every j)
is at most (q/m)^m. -/
theorem collision_count_bound (n m : ℕ) (hm : 2 ≤ m) (q : ℕ)
    (L : List (Fin (2 * m) × Cube n)) (hL : L.length ≤ q) :
    (∑ t : Fin (m - 1) → Cube n,
      (((Finset.univ.filter (fun y : Cube n =>
        (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ)) ≤
      ((q : ℝ) / m) ^ m := by sorry

end CyclicForrelation.Even
