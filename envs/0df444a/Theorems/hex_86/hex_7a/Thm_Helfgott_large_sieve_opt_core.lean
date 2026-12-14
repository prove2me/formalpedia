-- Prove2me | Theorems.hex_86.hex_7a.Thm_Helfgott_large_sieve_opt_core
-- name    : Helfgott.large_sieve_opt_core
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T01:28:42.368929+00:00
-- url     : https://prove2.me/theorems/867a0963-f569-5a89-b519-d213a956b9b9
-- title:
--   Optimal large sieve (raw Mathlib form)
-- statement:
--   **Optimal (Montgomery-Vaughan) large sieve, in raw Mathlib form.**
--
--   For a finite set of points $\alpha_r$ ($r\in s$) that are $\delta$-separated modulo $1$, with $0<\delta\le 1$, and any coefficients $a(n)$ ($M<n\le M+N$),
--   $$\sum_{r\in s}\Big|\sum_{M<n\le M+N}a(n)e(\alpha_r n)\Big|^2\le\Big(N-1+\frac1\delta\Big)\sum_{M<n\le M+N}|a(n)|^2,$$
--   where $e(x)=\exp(2\pi i x)$. This is [H, Lemma 5.1] / the optimal large sieve inequality; it is stated with no dependency on the ternary-Goldbach development so that it can be imported into any definition environment.
-- source:
--   Helfgott, The ternary Goldbach conjecture, Lemma 5.1 (Montgomery-Vaughan large sieve)

import Mathlib
open Real Finset
open scoped BigOperators Classical

namespace Helfgott
theorem large_sieve_opt_core {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * Complex.exp (2 * Real.pi * Complex.I * (α r * n))‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by sorry
end Helfgott
