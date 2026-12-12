-- Prove2me | Theorems.hex_a1.hex_5a.Thm_SutterCapApprox_claim_G_3
-- name    : SutterCapApprox.claim_G_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:29.792828+00:00
-- url     : https://prove2.me/theorems/a15a6b50-1e23-5607-a3ad-7045a765571b
-- title:
--   Claim G.3 (corrected: $A\ge0$ or $\xi_2=0$): perturbation bound for a ratio $A/B$
-- statement:
--   Let $A,B\in\mathbb R$ with $A\ge0$ or $\xi_2=0$, $\xi_1,\xi_2\ge0$, $B>\xi_2$, $\hat A\in[A-\xi_1,A+\xi_1]$ and $\hat B\in[B-\xi_2,B+\xi_2]$. Then for $Z:=A/B$ and $\hat Z:=\hat A/\hat B$,
--   $$|Z-\hat Z|\le\max\Big\{\frac AB-\frac{A-\xi_1}{B+\xi_2},\ \frac{A+\xi_1}{B-\xi_2}-\frac AB\Big\}.$$
--
--   Differences from the source:
--   - correction: A ∈ ℝ → A ≥ 0 or ξ₂ = 0; reason: false as printed for A < 0 and ξ₂ > 0: A = −1, B = 1, ξ₁ = 0, ξ₂ = 1/2, Â = −1, B̂ = 1 gives |Z − Ẑ| = 0 > max{−1/3, −1} = −1/3; in general for A < 0 < ξ₂ the choice Â = A − ξ₁, B̂ = B − ξ₂ gives Z − Ẑ = A/B − (A − ξ₁)/(B − ξ₂), which exceeds both terms of the max. With A ≥ 0 the extreme values of Ẑ are (A+ξ₁)/(B−ξ₂) and (A−ξ₁)/(B±ξ₂), within the bound; with ξ₂ = 0, |Z − Ẑ| ≤ ξ₁/B, which is the bound. Excluded cases: exactly A < 0 with ξ₂ > 0
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim G.3 (proof of Lemma 4.10), p. 33

import Mathlib

set_option autoImplicit false

namespace SutterCapApprox

/-- Claim G.3 (proof of Lemma 4.10, corrected), arXiv:1407.8202v1, p. 33. Let `A, B ∈ ℝ` with
`A ≥ 0` or `ξ₂ = 0` (added; the printed claim fails exactly when `A < 0` and `ξ₂ > 0`), `ξ₁, ξ₂ ≥ 0`, `B > ξ₂`,
`Â ∈ [A − ξ₁, A + ξ₁]` and `B̂ ∈ [B − ξ₂, B + ξ₂]`. Then for `Z := A/B` and `Ẑ := Â/B̂`,
`|Z − Ẑ| ≤ max {A/B − (A − ξ₁)/(B + ξ₂), (A + ξ₁)/(B − ξ₂) − A/B}`. -/
theorem claim_G_3 (A B ξ1 ξ2 Ahat Bhat : ℝ) (hA : 0 ≤ A ∨ ξ2 = 0) (hξ1 : 0 ≤ ξ1) (hξ2 : 0 ≤ ξ2)
    (hB : ξ2 < B) (hAhat : A - ξ1 ≤ Ahat ∧ Ahat ≤ A + ξ1)
    (hBhat : B - ξ2 ≤ Bhat ∧ Bhat ≤ B + ξ2) :
    |A / B - Ahat / Bhat| ≤ max (A / B - (A - ξ1) / (B + ξ2)) ((A + ξ1) / (B - ξ2) - A / B) := by sorry

end SutterCapApprox
