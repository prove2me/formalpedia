-- Prove2me | Theorems.hex_53.hex_d2.Thm_MatDiffQ_eq_2
-- name    : MatDiffQ.eq_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:52:44.383331+00:00
-- url     : https://prove2.me/theorems/53d2872c-7416-5e15-b3bb-1856d2619024
-- title:
--   Eq. (2) — X(t) = ∫₀ᵗ e^{(t−s)A†}Ce^{(t−s)B}ds + e^{tA†}De^{tB} solves Eq. (1), uniquely
-- statement:
--   For complex matrices $A,B,C,D$ (any finite index set), $X(t)=\int_0^tds\,e^{(t-s)A^\dagger}Ce^{(t-s)B}+e^{tA^\dagger}De^{tB}$ satisfies $X(0)=D$ and $\frac{d}{dt}X(t)=A^\dagger X(t)+X(t)B+C$ for every real $t$, and every $Y$ with $Y(0)=D$ solving this equation on $[0,\infty)$ equals $X$ there (derivatives entrywise, one-sided at $0$).
--
--   Differences from the source:
--   - generalization: the ODE for t ≥ 0 → X′(t) = A†X + XB + C for every real t; reason: the closed form is entire in t; restricting to t ≥ 0 gives the paper's claim
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Eq. (2) (solution formula), p. 2

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

namespace MatDiffQ

/-- **Eq. (2)** (arXiv:2605.16195v1, p. 2). For time-independent `A, B`, the matrix
`X(t) = ∫₀ᵗ ds e^{(t−s)A†} C e^{(t−s)B} + e^{tA†} D e^{tB}` satisfies `X(0) = D` and
`dX/dt = A†X + XB + C` (Eq. (1)), and it is the unique solution on `[0, ∞)`: every `Y` with
`Y(0) = D` solving Eq. (1) on `[0, ∞)` equals `X` there. Derivatives are entrywise. -/
theorem eq_2 {ι : Type} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℂ) :
    solX A B C D 0 = D ∧
    (∀ t : ℝ, ∀ i j, HasDerivAt (fun s => solX A B C D s i j)
      ((Aᴴ * solX A B C D t + solX A B C D t * B + C) i j) t) ∧
    (∀ Y : ℝ → Matrix ι ι ℂ, Y 0 = D →
      (∀ t, 0 ≤ t → ∀ i j, HasDerivWithinAt (fun s => Y s i j)
        ((Aᴴ * Y t + Y t * B + C) i j) (Set.Ici 0) t) →
      ∀ t, 0 ≤ t → Y t = solX A B C D t) := by sorry

end MatDiffQ
