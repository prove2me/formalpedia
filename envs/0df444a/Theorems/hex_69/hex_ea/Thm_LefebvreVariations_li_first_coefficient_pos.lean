-- Prove2me | Theorems.hex_69.hex_ea.Thm_LefebvreVariations_li_first_coefficient_pos
-- name    : LefebvreVariations.li_first_coefficient_pos
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:25:21.921014+00:00
-- url     : https://prove2.me/theorems/69ead1f4-924b-5850-9d69-f081d3c5a474
-- title:
--   Lefebvre's variations: the first Li coefficient is positive
-- statement:
--   Let $\xi(s)=\tfrac12\bigl(1+s(s-1)\Lambda_0(s)\bigr)$ be the Riemann xi function, where $\Lambda_0$ is the entire part of the completed zeta function. The first Li coefficient is strictly positive:
--   $$
--   \lambda_1=\frac{d}{ds}\log\xi(s)\Big|_{s=1}=1+\frac{\gamma}{2}-\frac12\log(4\pi)\;\approx\;0.0230957\;>\;0 .
--   $$
--
--   Li's criterion asks that $\lambda_n\ge 0$ for every $n\ge1$, where $\lambda_n=\frac1{(n-1)!}\frac{d^n}{ds^n}\bigl[s^{n-1}\log\xi(s)\bigr]_{s=1}$; it is equivalent to the Riemann hypothesis. The statement is the case $n=1$ of the criterion, the smallest one, and it is a strict inequality that rests on the value of Euler's constant against $\log 4\pi$.
--
--   **Formalization Note** In Lean, `xi s := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2`, and the coefficient is written as in `BroughanRH.liCoefficient` with its index shifted by one: the quantity `(iteratedDeriv (n+1) (fun s => s ^ n * Complex.log (xi s)) 1 / n!).re` is $\lambda_{n+1}$. The statement is the case `n = 0`, with a strict inequality; the principal logarithm is analytic near $s=1$ because $\xi(1)=1/2$.
--
--   **Why this is a variation.** This varies the open platform problem `BroughanRH.liPositive` (and `BroughanRH.liCoefficient`), Li's criterion: positivity of all Li coefficients, which is equivalent to the Riemann hypothesis. It is the smallest case, the first coefficient $\lambda_1=1+\gamma/2-\tfrac12\log 4\pi\approx 0.0231$, stated with the parent's own `xi` and index convention (shifted by one). It gives the base case that the infinite family must extend.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Xian-Jin Li, The positivity of a sequence of numbers and the Riemann hypothesis, J. Number Theory 65 (1997) 325-333 (Li's criterion). The closed form lambda_1 = 1 + gamma/2 - (1/2) log(4 pi) is due to Bombieri-Lagarias and Keiper (Keiper, Math. Comp. 58 (1992) 765-773, Power series expansions of Riemann's xi function). (All cited from memory; page numbers not verified.) The value 0.0230957... was recomputed numerically (mpmath, 80 digits) and agrees with the closed form. Origin of this statement: the case n = 1 of Li's criterion, formalized as the platform theorem BroughanRH.liCoefficient (its non-strict form) and BroughanRH.liPositive (strict form for all n); it is an elementary-analysis fact, a consequence of the definitions together with the numerical value of Euler's constant.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

/-- **The first Li coefficient is positive.** With `ξ(s) = (1 + s(s-1)Λ₀(s))/2` the Riemann xi function
(`Λ₀ = completedRiemannZeta₀`), the first Li coefficient
`λ₁ = (d/ds) log ξ (s) |_{s=1} = 1 + γ/2 - (1/2) log (4π) ≈ 0.0230957` is strictly positive. It is the case
`n = 0` (in the shifted indexing `λ_{n+1}`) of Li's criterion, which asks `λ_n ≥ 0` for every `n` and is
equivalent to the Riemann hypothesis (X.-J. Li, J. Number Theory 65 (1997) 325–333, cited from memory);
the closed form of `λ₁` goes back to Bombieri–Lagarias and Keiper (cited from memory).

**Formalization Note.** Same `xi` and same expression as `BroughanRH.liCoefficient`, at `n = 0`:
`iteratedDeriv 1 (fun s => s ^ 0 * log (xi s)) 1 / 0!`, whose real part is `λ₁`. The logarithm is
the principal one, which is analytic near `s = 1` because `ξ(1) = 1/2`. -/
theorem li_first_coefficient_pos :
    let xi (s : ℂ) : ℂ := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2
    0 < ((iteratedDeriv (0 + 1) (fun s : ℂ => s ^ (0 : ℕ) * Complex.log (xi s)) 1) /
      ((0 : ℕ).factorial : ℂ)).re := by
  sorry

end LefebvreVariations
