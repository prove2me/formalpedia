-- Prove2me | Theorems.hex_86.hex_9d.Thm_MatDiffQ_eq_A28
-- name    : MatDiffQ.eq_A28
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:49.767713+00:00
-- url     : https://prove2.me/theorems/869d5341-1ca7-5e12-bb8e-6f268e578684
-- title:
--   Eq. (A28) — κ_𝒜 ≤ C(a∫₀ᵗ‖e^{sA}‖ds + R max_s‖e^{sA}‖), any log-norm
-- statement:
--   There is a universal $C_0$ such that for every $A$, $a\ge\|A\|$, $a>0$, $t>0$ with $M=\lceil ta\rceil>1$, $R\ge1$, $h=t/M$ and every Taylor order $K$ with $\|V^m-e^{hmA}\|\le1/(M+R)$ for $1\le m\le M$ ($V=\sum_{k\le K}(hA)^k/k!$), the matrix $\mathcal A$ of (A14) is invertible and $\|\mathcal A\|\|\mathcal A^{-1}\|\le C_0\big(a\int_0^tds\|e^{sA}\|+R\max_{s\in[0,t]}\|e^{sA}\|\big)$.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: (A14): −V if m = n+1 and n ≤ M → −V on the subdiagonal blocks with n < M (the first M), −1 below; reason: the example (A17) and the inverse (A19)-(A20) use the first M subdiagonal blocks
--   - reading: K chosen as in (A23) with ϵ_hist ≤ 1 → any K with ‖V^m − e^{hmA}‖ ≤ 1/(M+R) for 1 ≤ m ≤ M; reason: (A23) with ϵ′ ≤ ϵ_hist/(M+R), ϵ_hist ≤ 1, is exactly what (A24)-(A25) use
--   - generalization: a ≥ ‖A‖ > 0 (Theorem 5's setting) → a ≥ ‖A‖ only; reason: the bound does not use ‖A‖ > 0; A = 0 is covered
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Eq. (A28) (condition-number bound), p. 14

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

namespace MatDiffQ

/-- **Eq. (A28)** (condition number of the history-state linear system; arXiv:2605.16195v1,
pp. 13-14, proof of Theorem 5). There is a universal constant `C₀` such that: for
`a ≥ ‖A‖`, `t > 0`, `M = ⌈ta⌉ > 1`, `R ≥ 1`, `h = t/M`, and a Taylor order `K` with
`‖V^m − e^{hmA}‖ ≤ 1/(M+R)` for `1 ≤ m ≤ M` (`V = ∑_{k≤K} (hA)^k/k!`, (A15), (A23) with
`ϵ_hist ≤ 1`), the matrix `𝒜` of (A14) is invertible and
`κ_𝒜 = ‖𝒜‖ ‖𝒜⁻¹‖ ≤ C₀ (a ∫₀ᵗ ds ‖e^{sA}‖ + R max_{s∈[0,t]} ‖e^{sA}‖)`, for arbitrary `A`
(no sign condition on the log-norm). -/
theorem eq_A28 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (a t : ℝ) (R K : ℕ),
        0 < a → specNorm A ≤ a → 0 < t → 1 < ⌈t * a⌉₊ → 1 ≤ R →
        (∀ m : ℕ, 1 ≤ m → m ≤ ⌈t * a⌉₊ →
          specNorm (taylorV A (t / ⌈t * a⌉₊) K ^ m - expT (t / ⌈t * a⌉₊ * m) A) ≤
            1 / ((⌈t * a⌉₊ : ℝ) + R)) →
        IsUnit (sysMat A (t / ⌈t * a⌉₊) K ⌈t * a⌉₊ R) ∧
          specNorm (sysMat A (t / ⌈t * a⌉₊) K ⌈t * a⌉₊ R) *
              specNorm (sysMat A (t / ⌈t * a⌉₊) K ⌈t * a⌉₊ R)⁻¹ ≤
            C₀ * (a * intExpNorm A t + R * maxExpNorm A t) := by sorry

end MatDiffQ
