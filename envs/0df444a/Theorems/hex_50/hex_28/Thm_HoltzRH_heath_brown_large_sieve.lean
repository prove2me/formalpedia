-- Prove2me | Theorems.hex_50.hex_28.Thm_HoltzRH_heath_brown_large_sieve
-- name    : HoltzRH.heath_brown_large_sieve
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-04T14:10:28.583723+00:00
-- url     : https://prove2.me/theorems/50284ca1-974a-5bfe-8d65-bf02da6fd2a2
-- title:
--   Heath-Brown's large sieve for real characters
-- statement:
--   **Theorem (Heath-Brown, 1995).** For every $\varepsilon > 0$ there is a constant $C = C(\varepsilon)$ such that for all integers $M, N \ge 1$ and all complex numbers $a_n$,
--   $$\sum_{\substack{m \le M \\ m \text{ odd, squarefree}}} \Biggl|\, \sum_{\substack{n \le N \\ n \text{ odd, squarefree}}} a_n \left(\frac{n}{m}\right) \Biggr|^2 \le C\,(MN)^{\varepsilon}\,(M+N) \sum_{\substack{n \le N \\ n \text{ odd, squarefree}}} |a_n|^2,$$
--   where $\left(\frac{n}{m}\right)$ is the Jacobi symbol.
--
--   This is the quadratic large sieve. Holtz uses it in Lemma 3.1 to show that, on average over admissible primes $d$, a mollified Dirichlet polynomial twisted by $\chi_d$ is small.
-- source:
--   D. R. Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995), 235-275, Theorem 1; cited in O. Holtz, arXiv:2612.03144, proof of Lemma 3.1

import Mathlib

namespace HoltzRH
open Finset
theorem heath_brown_large_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a : ℕ → ℂ,
      ∑ m ∈ (Icc 1 M).filter (fun m => Odd m ∧ Squarefree m),
          ‖∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n),
              a n * ((jacobiSym n m : ℤ) : ℂ)‖ ^ 2
        ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
            ∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n), ‖a n‖ ^ 2 := by
  sorry
end HoltzRH
