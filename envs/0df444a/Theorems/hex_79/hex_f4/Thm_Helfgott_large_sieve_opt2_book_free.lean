-- Prove2me | Theorems.hex_79.hex_f4.Thm_Helfgott_large_sieve_opt2_book_free
-- name    : Helfgott.large_sieve_opt2_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T14:09:33.828576+00:00
-- url     : https://prove2.me/theorems/79f4dcd2-afdc-5402-865a-73bd510252d0
-- title:
--   Helfgott.large_sieve_opt2_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.large_sieve_opt2_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.large_sieve_opt2_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
open Real Finset MeasureTheory

namespace Helfgott

/-- **Large sieve** (Montgomery–Vaughan). -/
theorem large_sieve_opt2_book_free {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by sorry

end Helfgott
