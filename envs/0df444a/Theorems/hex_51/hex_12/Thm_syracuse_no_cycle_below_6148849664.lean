-- Prove2me | Theorems.hex_51.hex_12.Thm_syracuse_no_cycle_below_6148849664
-- name    : syracuse_no_cycle_below_6148849664
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T15:44:43.177567+00:00
-- url     : https://prove2.me/theorems/511220de-17ea-5da1-818e-6173d949ebd8
-- title:
--   No nontrivial Syracuse cycle meets $[1,\ 6{,}148{,}849{,}664)$
-- statement:
--   Let $T(n)$ be the Syracuse map, the odd part of $3n+1$. Suppose $0<m<6{,}148{,}849{,}664$ and $T^{p}(m)=m$ for some $p>0$. Then $m=1$.
--
--   No minimality of the return time $p$ is assumed. Equivalently, every element of a nontrivial cycle of $T$ is at least
--
--   $$6{,}148{,}849{,}664 = 8\cdot 768{,}606{,}208.$$
--
--   This raises the cutoff $1{,}241{,}513{,}984$ of [the previous baseline](https://prove2.me/theorems/5d3c2fac-154a-47de-9f0a-aa80128e8188) by 390 further descent bands of width $12\cdot 2^{20}$. The new cutoff is chosen as the first band endpoint above $8\cdot 768{,}381{,}284$, the least cycle minimum for which the three-consecutive-entries budget confines the valuation mean $K/p$ of a cycle below the convergent $125743/79335$ of $\log_2 3$. It is a finite statement, an instance of the verification of the Collatz conjecture below $2^{68}$.
-- source:
--   D. Barina, Convergence verification of the Collatz problem, The Journal of Supercomputing 77 (2021), 2681-2688, https://doi.org/10.1007/s11227-020-03368-x, Section 1 (all starting values below 2^68 converge to 1); this theorem is the finite instance below 6,148,849,664.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_no_cycle_below_6148849664 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hlt : m < 6148849664)
    (hcycle : syracuseStep^[p] m = m) : m = 1 := by sorry
