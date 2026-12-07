-- Prove2me | Theorems.hex_c6.hex_74.Thm_syracuse_descent_coprime_to_six_4160749568_to_4173332480
-- name    : syracuse_descent_coprime_to_six_4160749568_to_4173332480
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T14:42:48.215273+00:00
-- url     : https://prove2.me/theorems/c6740be1-4d62-5d4e-a337-6298e6c85c48
-- title:
--   Syracuse descent for starts coprime to 6 in $[4{,}160{,}749{,}568,\ 4{,}173{,}332{,}480)$
-- statement:
--   Let $T(n)$ be the Syracuse map, which sends $n$ to the odd part of $3n+1$. Let $x$ be an integer with
--
--   $$4{,}160{,}749{,}568\le x<4{,}173{,}332{,}480$$
--
--   that is divisible by neither $2$ nor $3$. Then some iterate of $T$ is strictly smaller than the starting value:
--
--   $$\exists\, t\in\mathbb N,\qquad T^{t}(x)<x.$$
--
--   The band has width $12\cdot 2^{20}=12{,}582{,}912$ and is band 233 of 390 in a partition of $[1{,}241{,}513{,}984,\ 6{,}148{,}849{,}664)$, continuing the 97 bands of the same width between $20{,}971{,}520$ and $1{,}241{,}513{,}984$. Multiples of $3$ are left out on purpose: a value $T(y)$ is never divisible by $3$, so no multiple of $3$ lies on a cycle of $T$, and the statement is exactly what is needed to show that the least element of a Syracuse cycle cannot lie in this band. This is a finite statement, an instance of the computational verification of the Collatz conjecture for all starting values below $2^{68}$.
-- source:
--   D. Barina, Convergence verification of the Collatz problem, The Journal of Supercomputing 77 (2021), 2681-2688, https://doi.org/10.1007/s11227-020-03368-x, Section 1 (all starting values below 2^68 converge to 1); this theorem is the finite instance for the stated band, in the stopping-time form of R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976), 241-252.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_descent_coprime_to_six_4160749568_to_4173332480 (x : ℕ) (hl : 4160749568 ≤ x) (hu : x < 4173332480)
    (hodd : ¬2 ∣ x) (hthree : ¬3 ∣ x) : ∃ t : ℕ, syracuseStep^[t] x < x := by sorry
