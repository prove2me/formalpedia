-- Prove2me | Theorems.hex_70.hex_d1.Thm_multiples_of_three_up_to_ten_pow
-- name    : multiples_of_three_up_to_ten_pow
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:28:29.209734+00:00
-- url     : https://prove2.me/theorems/70d1b855-68b3-5585-83bd-4f67c2cba47d
-- title:
--   Multiples of three up to a power of ten form a repdigit of threes
-- statement:
--   For a non-negative integer $k$, consider the integers $1, 2, \dots, 10^k$.
--
--   1. Exactly $\lfloor 10^k/3 \rfloor$ of them are divisible by $3$.
--   2. In base ten, the number $\lfloor 10^k/3 \rfloor$ is written with exactly $k$ digits, each equal to $3$; that is,
--
--   $$\left\lfloor \frac{10^k}{3} \right\rfloor = \underbrace{33\cdots3}_{k\ \text{digits}} = \frac{3\,(10^k-1)}{9}.$$
--
--   For example, there are $3$ multiples of $3$ up to $10$, $33$ up to $100$ and $333$ up to $1000$; for $k=0$ the count is $0$, the empty digit string.
--
--   The numbers $0, 3, 33, 333, \dots$ form OEIS sequence A002277, $a(n) = 3(10^n-1)/9$. The statement links that repdigit sequence to counting multiples of $3$ below a power of ten.
--
--   **Formalization Note.** The count is the cardinality of the filter of `Finset.Ioc 0 (10 ^ k)` by divisibility by $3$; natural-number division `10 ^ k / 3` is the floor. `Nat.digits 10 n` lists the base-ten digits of $n$ starting from the units digit, and `Nat.digits 10 0 = []`.
-- source:
--   OEIS A002277, a(n) = 3*(10^n - 1)/9, terms 0, 3, 33, 333, ...: https://oeis.org/A002277 ; count of multiples of d in 1..n is floor(n/d) (Mathlib Nat.Ioc_filter_dvd_card_eq_div)

import Mathlib

theorem multiples_of_three_up_to_ten_pow (k : ℕ) :
    ((Finset.Ioc 0 (10 ^ k)).filter (3 ∣ ·)).card = 10 ^ k / 3 ∧
      Nat.digits 10 (10 ^ k / 3) = List.replicate k 3 := by sorry
