-- Prove2me | Theorems.hex_54.hex_0e.Thm_syracuse_descent_coprime_to_six_6136266752_to_6148849664
-- name    : syracuse_descent_coprime_to_six_6136266752_to_6148849664
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T14:44:46.684873+00:00
-- url     : https://prove2.me/theorems/540e02b4-441e-58e1-89d7-13cd8abe2eca
-- title:
--   Syracuse descent for starts coprime to 6 in $[6{,}136{,}266{,}752,\ 6{,}148{,}849{,}664)$
-- statement:
--   Let $T(n)$ be the Syracuse map, which sends $n$ to the odd part of $3n+1$. Let $x$ be an integer with
--
--   $$6{,}136{,}266{,}752\le x<6{,}148{,}849{,}664$$
--
--   that is divisible by neither $2$ nor $3$. Then some iterate of $T$ is strictly smaller than the starting value:
--
--   $$\exists\, t\in\mathbb N,\qquad T^{t}(x)<x.$$
--
--   The band has width $12\cdot 2^{20}=12{,}582{,}912$ and is band 390 of 390 in a partition of $[1{,}241{,}513{,}984,\ 6{,}148{,}849{,}664)$, continuing the 97 bands of the same width between $20{,}971{,}520$ and $1{,}241{,}513{,}984$. Multiples of $3$ are left out on purpose: a value $T(y)$ is never divisible by $3$, so no multiple of $3$ lies on a cycle of $T$, and the statement is exactly what is needed to show that the least element of a Syracuse cycle cannot lie in this band. This is a finite statement, an instance of the computational verification of the Collatz conjecture for all starting values below $2^{68}$.
-- source:
--   D. Barina, Convergence verification of the Collatz problem, The Journal of Supercomputing 77 (2021), 2681-2688, https://doi.org/10.1007/s11227-020-03368-x, Section 1 (all starting values below 2^68 converge to 1); this theorem is the finite instance for the stated band, in the stopping-time form of R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976), 241-252.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_descent_coprime_to_six_6136266752_to_6148849664 (x : ℕ) (hl : 6136266752 ≤ x) (hu : x < 6148849664)
    (hodd : ¬2 ∣ x) (hthree : ¬3 ∣ x) : ∃ t : ℕ, syracuseStep^[t] x < x := by sorry
