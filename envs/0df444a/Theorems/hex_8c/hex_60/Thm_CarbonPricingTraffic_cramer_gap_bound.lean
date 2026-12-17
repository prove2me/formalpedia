-- Prove2me | Theorems.hex_8c.hex_60.Thm_CarbonPricingTraffic_cramer_gap_bound
-- name    : CarbonPricingTraffic.cramer_gap_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:39:55.35249+00:00
-- url     : https://prove2.me/theorems/8c60ea41-3b6e-5cc4-91ed-50096eefe7eb
-- title:
--   Cramer gap bound $\lambda^+-\lambda^-\ge(\eta\mu)^{-2\eta}$ (proof of Theorem 5.2)
-- statement:
--   Let $\eta,\mu\in\mathbb N$ and let $A^+,B^+,A^-,B^-$ be $\eta\times\eta$ matrices with integer entries of absolute value at most $\mu$, with $\det B^+\neq0$ and $\det B^-\neq0$. Put
--   $$
--   \lambda^+=\frac{\det A^+}{\det B^+},\qquad \lambda^-=\frac{\det A^-}{\det B^-}.
--   $$
--   If $\lambda^-<\lambda^+$, then
--   $$
--   \lambda^+-\lambda^-\ \ge\ \frac{1}{|\det B^+\det B^-|}\ \ge\ \frac{1}{(\eta\mu)^{2\eta}} .
--   $$
--
--   In the proof of Theorem 5.2, $\lambda^-=\min\Lambda(\mathcal S)$ and $\lambda^+=\max\Lambda(\mathcal S)$ are optimal values of the linear program $(\mathrm{LP}_{\mathcal S})$ attained at basic feasible solutions. By Cramer's rule they are such determinant quotients, with coefficients in the set $M$ of absolute input data (after scaling to integers) and $\mu=\max M$. The bound shows that the binary search over $[0,\hat\lambda+1]$ terminates after at most $\lceil\log((\hat\lambda+1)(\eta\mu)^{2\eta})\rceil$ iterations.
--
--   **Formalization Note.** The determinant bound $|\det B|\le\eta!\,\mu^\eta\le(\eta\mu)^\eta$ replaces the paper's appeal to Hadamard's inequality; it gives the same final bound.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 33 (display 'λ+ − λ− = det(A+)/det(B+) − det(A−)/det(B−) ≥ 1/|det(B+)det(B−)| ≥ 1/(ημ)^{2η}')

import Mathlib

namespace CarbonPricingTraffic

/-- The Cramer-rule gap bound in the running-time analysis of Theorem 5.2 (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2,
p. 33). If `λ⁺ = det(A⁺)/det(B⁺)` and `λ⁻ = det(A⁻)/det(B⁻)` for integer `η × η` matrices whose
entries have absolute value at most `μ`, and `λ⁻ < λ⁺`, then `λ⁺ − λ⁻ ≥ 1/(ημ)^{2η}`. -/
theorem cramer_gap_bound (η μ : ℕ) (Ap Bp Am Bm : Matrix (Fin η) (Fin η) ℤ)
    (hAp : ∀ i j, |Ap i j| ≤ μ) (hBp : ∀ i j, |Bp i j| ≤ μ)
    (hAm : ∀ i j, |Am i j| ≤ μ) (hBm : ∀ i j, |Bm i j| ≤ μ)
    (hBp0 : Bp.det ≠ 0) (hBm0 : Bm.det ≠ 0)
    (hlt : (Am.det : ℝ) / Bm.det < (Ap.det : ℝ) / Bp.det) :
    1 / ((η : ℝ) * μ) ^ (2 * η) ≤ (Ap.det : ℝ) / Bp.det - (Am.det : ℝ) / Bm.det := by sorry

end CarbonPricingTraffic
