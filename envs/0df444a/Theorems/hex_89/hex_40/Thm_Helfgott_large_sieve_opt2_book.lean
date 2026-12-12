-- Prove2me | Theorems.hex_89.hex_40.Thm_Helfgott_large_sieve_opt2_book
-- name    : Helfgott.large_sieve_opt2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:02:56.384526+00:00
-- url     : https://prove2.me/theorems/89402ab0-6a93-5eae-927f-f4d289a6d31f
-- title:
--   Helfgott.large_sieve_opt2_book
-- statement:
--   Let $s$ be a finite set, $\alpha_r$ real numbers that are $\delta$-separated modulo $1$ ($0<\delta\le1$), $M,N$ nonnegative integers and $(a_n)$ complex numbers. Then $$\sum_{r\in s}\Big|\sum_{M<n\le M+N}a_n e(\alpha_r n)\Big|^2\le \big(N-1+\delta^{-1}\big)\sum_{M<n\le M+N}|a_n|^2 .$$ This is the large sieve inequality of Montgomery and Vaughan (Mathematika 20 (1973), Thm. 1); it is the single analytic engine behind every second-moment estimate needed for the Type II sums (Lemma 5.2.1, Lemma 5.2.3, and (5.56)).

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2

open Real Finset MeasureTheory

namespace Helfgott

/-- **Large sieve** (Montgomery–Vaughan). -/
theorem large_sieve_opt2_book {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by sorry

end Helfgott
