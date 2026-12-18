-- Prove2me | Theorems.hex_d3.hex_18.Thm_LefebvreVariations_ramanujan_zeta_formula_positive_index
-- name    : LefebvreVariations.ramanujan_zeta_formula_positive_index
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:49:10.974897+00:00
-- url     : https://prove2.me/theorems/d31826de-1827-5010-ac43-524fd3948f12
-- title:
--   Lefebvre's variations, No. 338 — on a theme by Ramanujan: Ramanujan's formula for the odd zeta values zeta(2n+1) at positive integers n
-- statement:
--   Let $\alpha,\beta>0$ with $\alpha\beta=\pi^2$ and let $n$ be a positive integer. Then the two series below converge and
--   $$
--   \alpha^{-n}\Bigl\{\tfrac12\zeta(2n+1)+\sum_{k\ge1}\frac{k^{-2n-1}}{e^{2\alpha k}-1}\Bigr\}
--   =(-\beta)^{-n}\Bigl\{\tfrac12\zeta(2n+1)+\sum_{k\ge1}\frac{k^{-2n-1}}{e^{2\beta k}-1}\Bigr\}
--   -2^{2n}\sum_{j=0}^{n+1}(-1)^{j}\frac{B_{2j}}{(2j)!}\frac{B_{2n+2-2j}}{(2n+2-2j)!}\,\alpha^{n+1-j}\beta^{j}.
--   $$
--
--   This is Ramanujan's formula for the odd zeta values, and for $\alpha=\beta=\pi$ it expresses $\zeta(2n+1)$ through a rapidly convergent Lambert-type series. Only positive indices $n$ are asserted here.
--
--   **Formalization Note** `n : ℤ` with `0 < n`, the sums are given by `HasSum` over `k : ℕ` with the shift `k + 1`, `(riemannZeta (2*n+1)).re` is the real part of Mathlib's zeta at a real point, `bernoulli` is Mathlib's Bernoulli number (with $B_1=-1/2$, irrelevant here since only even indices occur), and the finite sum runs over `Finset.range (n+2).toNat`.
--
--   **Why this is a variation.** Variation on RamanujanNotebooks.entry_14_21_i (Open), Ramanujan's formula for zeta(2n+1) for every nonzero integer n. Here n is restricted to positive integers (the case n < 0 is not asserted), so this is the n > 0 half of the parent's hypothesis range, strictly smaller. The parent's formalisation was checked numerically for n > 0 and matches the classical formula. It subsumes the fixed cases n = 1 (zeta(3)) and n = 2 (zeta(5), the Lambert-series form of the lost notebook), which were therefore not published separately.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   B. C. Berndt and A. Straub, Ramanujan's formula for zeta(2n+1), arXiv:1701.02964 (survey preprint; only the abstract page was re-read, theorem number not re-verified, the formula is cited from memory as Theorem 1.1 there); Ramanujan's Notebooks Part II, Chapter 14, Entry 21(i) (book not read, cited from memory). Truth established independently: the exact formal statement (zpow conventions, Mathlib bernoulli, (-beta)^(-n)) was evaluated with mpmath at 60 digits for n = 1..5 and alpha in {0.3, 1, pi, 5, 12}; all differences are below 1e-57.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem ramanujan_zeta_formula_positive_index (α β : ℝ) (n : ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) (hn : 0 < n) :
    ∃ S T : ℝ,
      HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 * n + 1)) /
        (Real.exp (2 * α * ((k : ℝ) + 1)) - 1)) S ∧
      HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 * n + 1)) /
        (Real.exp (2 * β * ((k : ℝ) + 1)) - 1)) T ∧
      α ^ (-n) * ((riemannZeta (2 * (n : ℂ) + 1)).re / 2 + S) =
        (-β) ^ (-n) * ((riemannZeta (2 * (n : ℂ) + 1)).re / 2 + T)
          - (2 : ℝ) ^ (2 * n) * ∑ k ∈ Finset.range (n + 2).toNat,
              (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ) *
                (bernoulli (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) /
                (Nat.factorial (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) *
                α ^ (n + 1 - (k : ℤ)) * β ^ k := by
  sorry

end LefebvreVariations
