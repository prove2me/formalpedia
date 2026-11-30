-- Prove2me | Theorems.hex_8a.hex_82.Thm_MulticolourRamsey_lemma_A_1
-- name    : MulticolourRamsey.lemma_A_1
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T13:03:43.215953+00:00
-- url     : https://prove2.me/theorems/8a821608-2ead-5db5-b1af-6b19270b4eb4
-- title:
--   Lemma A.1 — the multinomial bound with one shortened colour class
-- statement:
--   Let $r\ge2$ and $3\le t\le k$ be integers. Take the $r$-entry multiplicity vector with every entry $k$ except for one entry of size $k-t$. Its multinomial coefficient satisfies
--   $$\binom{rk-t}{k,\ldots,k,k-t}\ \le\ \exp\!\left(-\frac{(r-1)t^2}{3rk}\right)r^{rk-t}.$$
--   The choice of the shortened coordinate is arbitrary.
-- source:
--   Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197v2, Appendix A, Lemma A.1, in the range r ≥ 2 used for Theorem 5.1. https://arxiv.org/html/2410.17197v2#A1

import Mathlib
open scoped BigOperators

namespace MulticolourRamsey

theorem lemma_A_1 (r k t : ℕ) (hr : 2 ≤ r) (ht : 3 ≤ t) (htk : t ≤ k) (j : Fin r) :
    (Nat.multinomial (Finset.univ : Finset (Fin r)) (Function.update (fun _ => k) j (k - t)) : ℝ) ≤
      Real.exp (-(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k))) *
        (r : ℝ) ^ (r*k - t) := by sorry
end MulticolourRamsey
