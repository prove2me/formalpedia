-- Prove2me | Theorems.hex_89.hex_88.Thm_Antihydra_nonneg_first_2996805
-- name    : Antihydra.nonneg_first_2996805
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-10T00:47:42.885768+00:00
-- url     : https://prove2.me/theorems/898845eb-da22-5b2c-9f81-fce3f16f51f7
-- title:
--   Antihydra: the counter stays nonnegative for the first 2,996,805 steps
-- statement:
--   Let $a_0=8$ and $a_{n+1}=\lfloor 3a_n/2\rfloor$, and define the integer counter $b$ by $b_0=0$ and
--
--   $$
--   b_{n+1}=\begin{cases} b_n+2, & a_n \text{ even},\\ b_n-1, & a_n \text{ odd}.\end{cases}
--   $$
--
--   Then
--
--   $$
--   b_n\ge 0\qquad\text{for all } 0\le n\le 2\,996\,805 .
--   $$
--
--   The Antihydra problem asks whether $b_n\ge 0$ for every $n$. This finite case extends the range $n\le 1\,498\,503$ of the platform theorem `Antihydra.nonneg_first_1498503`, and can be used to push the horizon of the open tail statements of the QED-E050 decomposition from $1\,498\,503$ to $2\,996\,805$.
--
--   **Formalization Note** The hypotheses are those of `Antihydra.nonneg_first_100000`: arbitrary functions `a : ℕ → ℕ` and `b : ℕ → ℤ` satisfying the stated initial values and recurrences, with natural-number floor division.
-- source:
--   Bounded case of the open platform theorem Antihydra.cumulative_odd_never_more_than_twice_even (same sequences, hypotheses and conclusion, with n restricted to n ≤ 2996805); extends the platform theorem Antihydra.nonneg_first_1498503. The bound comes from a direct computation of the sequence (exact integer arithmetic), not from a published source.

namespace Antihydra
theorem nonneg_first_2996805
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, n ≤ 2996805 → b n ≥ 0 := by
  sorry
end Antihydra
