-- Prove2me | Theorems.hex_c9.hex_01.Thm_ChenCapacityTerminals_Exact_Arb_bisection_steps
-- name    : ChenCapacityTerminals.Exact.Arb.bisection_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:20:54.806898+00:00
-- url     : https://prove2.me/theorems/c901597e-7645-4e5b-a076-7ad4fb63c738
-- title:
--   Corollary 5.1: $(a+3)\lceil\log_2 n\rceil+1$ bisection steps reach width $<n^{-3}$
-- statement:
--   This is the iteration count of the bisection in the proof of Corollary 5.1 (weighted arboricity).
--
--   Let $n\ge2$ and let the total weight satisfy $c(E)\le n^a$ for a constant $a$; multiplicities are polynomially bounded. Bisecting $[0,c(E)]$ halves the interval each step. After
--   $$k=(a+3)\lceil\log_2n\rceil+1$$
--   steps the width is below $n^{-3}$:
--   $$\frac{c(E)}{2^{k}}<\frac1{n^3}.$$
--   So $O(\log n)$ threshold tests suffice to isolate $\Gamma_f$, which is the unique rational with denominator at most $n-1$ in the final interval.
--
--   In the paper: "For positive total weight, bisect $[0,c(E)]$ to width less than $n^{-3}$ … There are $O(\log n)$ iterations."
--
--   **Formalization Note.** $\lceil\log_2 n\rceil$ is `Nat.clog 2 n`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'For positive total weight, bisect [0, c(E)] to width less than n^{-3} ... There are O(log n) iterations.'

import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

theorem bisection_steps (n a : ℕ) (hn : 2 ≤ n) (C : ℝ) (hC : C ≤ (n : ℝ) ^ a) :
    -- (a + 3)⌈log₂ n⌉ + 1 halvings of [0, C] reach width below n^{-3}
    C / 2 ^ ((a + 3) * Nat.clog 2 n + 1) < 1 / (n : ℝ) ^ 3 := by sorry

end ChenCapacityTerminals.Exact.Arb
