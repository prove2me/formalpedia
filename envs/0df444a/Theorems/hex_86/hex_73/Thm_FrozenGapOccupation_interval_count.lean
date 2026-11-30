-- Prove2me | Theorems.hex_86.hex_73.Thm_FrozenGapOccupation_interval_count
-- name    : FrozenGapOccupation.interval_count
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:34:20.101133+00:00
-- url     : https://prove2.me/theorems/8673060c-92cb-443b-a9ed-3ff3a8a49053
-- title:
--   Interval count for forward-closed sets of two affine branches: fewer than 2 W^(3/40) points in any window of width W
-- statement:
--   Let $c_1,c_2$ be integers and let $s$ be a finite set of integers, all congruent to $9$ modulo $10$, such that every $x\in s$ satisfies either $2048\mid 2187x+c_1$ and $(2187x+c_1)/2048\in s$, or $65536\mid 59049x+c_2$ and $(59049x+c_2)/65536\in s$. Then for every integer $Y$ and every $W\ge1$, the number $N$ of elements of $s$ in $[Y,Y+W)$ satisfies $N^{40}<2^{40}W^3$, i.e. $N<2W^{3/40}$. Proof: two elements following the same word $w$ differ by a multiple of $10\cdot2^{K(w)}$; by induction on $k$, a set of elements pairwise distinct modulo $10\cdot2^k$ splits by first letter into parts mapping injectively to elements pairwise distinct modulo $10\cdot2^{k-11}$ or $10\cdot2^{k-16}$, which gives a Kraft-type count with $2^{-33/40}+2^{-48/40}<1$; choosing $k$ from $W$ gives the bound. With $c_1=189$, $c_2=5103$ this is the elementary occupation bound for integer cycles of the strict frozen-gap maps $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$ lying in the native section $x\equiv9\pmod{10}$.
-- source:
--   Collatz frozen-gap project (private), occupation count.

import Mathlib

namespace FrozenGapOccupation
theorem interval_count (c₁ c₂ : ℤ) (s : Finset ℤ) (hmod : ∀ x ∈ s, x % 10 = 9)
    (hstep : ∀ x ∈ s, (2048 ∣ 2187 * x + c₁ ∧ (2187 * x + c₁) / 2048 ∈ s) ∨
      (65536 ∣ 59049 * x + c₂ ∧ (59049 * x + c₂) / 65536 ∈ s))
    (Y : ℤ) (W : ℕ) (hW : 1 ≤ W) :
    (s.filter (fun x => Y ≤ x ∧ x < Y + W)).card ^ 40 < 2 ^ 40 * W ^ 3 := by sorry
end FrozenGapOccupation
