-- Prove2me | Theorems.hex_ce.hex_a6.Thm_QACTC0_claim_29
-- name    : QACTC0.claim_29
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:40.872184+00:00
-- url     : https://prove2.me/theorems/cea6b36d-9b32-5de0-8b5b-0911b61bf61f
-- title:
--   Claim 29 (proof of Theorem 27) — $\||\rho_x\rangle-|W_x\rangle^{\otimes m}\|_2\le2\sqrt n\,2^{-t/2}=2^{-\mathrm{polylog}(n)}$
-- statement:
--   **Claim 29.** For all $n\ge1$ and $m,t\in\mathbb N$ with $2e\,m\le n\,t$, and every $x\in\{0,1\}^n$,
--   $$\big\||\rho_x\rangle-|W_x\rangle^{\otimes m}\big\|_2\le2\sqrt n\cdot2^{-t/2},$$
--   where $|W_x\rangle^{\otimes m}=n^{-m/2}\sum_{a\in[n]^m}(-1)^{\sum_i x_i|A_a[i]|}|A_a\rangle$ and $|\rho_x\rangle=n^{-m/2}\sum_{a\in[n]^m}(-1)^{\sum_i x_i f_t(A_a[i])}|A_a\rangle$ (Eq. (9)), with $f_t(z)=\mathrm{Parity}(z)$ if $|z|\le t$ and $0$ otherwise. For the paper's $t=h\,m/n$ with $h=\mathrm{polylog}(n)\ge2e$ (so $t=\mathrm{polylog}(n)$), the bound is $2^{-\mathrm{polylog}(n)}$.
--
--   Differences from the source:
--   - generalization: the paper's parameters $m=n\cdot\mathrm{polylog}(n)$, $t=h\,m/n$, $h=\mathrm{polylog}(n)$ → every $n\ge1$ and $m,t$ with $2e\,m\le n\,t$; reason: the paper's choice satisfies $2em\le nt$ as soon as $h\ge2e$, so it specializes to the paper's setting
--   - reading: the $\ell_2$ distance is $2^{-\mathrm{polylog}(n)}$ (exponents left unspecified) → the explicit bound $\||\rho_x\rangle-|W_x\rangle^{\otimes m}\|_2\le2\sqrt n\,2^{-t/2}$; reason: the printed claim fixes no exponents; the explicit bound is $2^{-\mathrm{polylog}(n)}$ exactly when $t=\mathrm{polylog}(n)$ exceeds $\log_2 n$, as in the paper
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Claim 29 (proof of Theorem 27), p. 25

import Mathlib
import Definitions.hex_67.hex_ed.Def_QACTC0_WStates

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix

namespace QACTC0

/-- **Claim 29** (proof of Theorem 27; arXiv:2601.03243v1, p. 25). The `ℓ₂` distance between `|ρ_x⟩`
and `|W_x⟩^{⊗m}` is `2^{−polylog(n)}`. Stated as an explicit bound: whenever `2e·m ≤ n·t` (the
paper's `t = h·m/n` with `h = polylog(n) ≥ 2e`),
`‖ρ_x − W_x^{⊗m}‖₂ ≤ 2√n · 2^{−t/2}`, which is `2^{−polylog(n)}` for `t = polylog(n)`. Here
`ρ_x = ρ_x^{(t)}` uses the truncated parity `f_t` (Eq. (9)). -/
theorem claim_29 :
    ∀ n m t : ℕ, 1 ≤ n → 2 * Real.exp 1 * (m : ℝ) ≤ (n : ℝ) * (t : ℝ) → ∀ x : Fin n → Bool,
      Real.sqrt (∑ y, ‖rhoState n m t x y - wxPow n m x y‖ ^ 2) ≤
        2 * Real.sqrt n * (2 : ℝ) ^ (-((t : ℝ) / 2)) := by sorry

end QACTC0
