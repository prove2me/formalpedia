-- Prove2me | Theorems.hex_8b.hex_53.Thm_syracuse_descent_coprime_to_six_combined_1619001344_to_1996488704
-- name    : syracuse_descent_coprime_to_six_combined_1619001344_to_1996488704
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T15:40:32.166604+00:00
-- url     : https://prove2.me/theorems/8b5389dd-a98c-51aa-b374-78f59d8a83c1
-- title:
--   Syracuse descent for starts coprime to 6 in $[1{,}619{,}001{,}344,\ 1{,}996{,}488{,}704)$ (30 bands)
-- statement:
--   Let $T(n)$ be the Syracuse map, which sends $n$ to the odd part of $3n+1$. Let $n$ be an integer with
--
--   $$1{,}619{,}001{,}344\le n<1{,}996{,}488{,}704$$
--
--   that is divisible by neither $2$ nor $3$. Then some iterate of $T$ is strictly smaller than the starting value:
--
--   $$\exists\, t\in\mathbb N,\qquad T^{t}(n)<n.$$
--
--   The interval has length $30\cdot 12\cdot 2^{20}=377{,}487{,}360$. It is the union of bands 31 to 60 of the partition of $[1{,}241{,}513{,}984,\ 6{,}148{,}849{,}664)$ into 390 bands of width $12\cdot 2^{20}$, each of which is a separate kernel-checked theorem. The statement packages them into one interval, in the same way as the three combined intervals covering $[20{,}971{,}520,\ 1{,}241{,}513{,}984)$, so that later results can cite a single theorem. Multiples of $3$ are left out because no value $T(y)$ is divisible by $3$; the statement is what an orbit-minimum argument needs to exclude Syracuse cycles whose least element lies in the interval.
-- source:
--   D. Barina, Convergence verification of the Collatz problem, The Journal of Supercomputing 77 (2021), 2681-2688, https://doi.org/10.1007/s11227-020-03368-x, Section 1 (all starting values below 2^68 converge to 1); this theorem is the finite instance for the stated interval, in the stopping-time form of R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976), 241-252.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_descent_coprime_to_six_combined_1619001344_to_1996488704 (n : ℕ) (hl : 1619001344 ≤ n) (hu : n < 1996488704) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by sorry
