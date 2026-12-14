-- Prove2me | Theorems.hex_57.hex_0d.Thm_ExpProductFormula_eq_81_84
-- name    : ExpProductFormula.eq_81_84
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:35.342058+00:00
-- url     : https://prove2.me/theorems/570dbaa7-6c5d-5f5f-a19b-bd56d2d30ead
-- title:
--   Eqs. (81)–(84): δ_{f(A)g(A)} = f(A)δ_{g(A)} + g(A)δ_{f(A)} − δ_{g(A)}δ_{f(A)} and its rewritings
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$. (a) $\delta_{XY}=X\delta_Y+Y\delta_X-\delta_Y\delta_X$ (as hyperoperators, $L_X\delta_Y+L_Y\delta_X-\delta_Y\delta_X$) for all $X,Y$, in particular for $X=f(A)$, $Y=g(A)$ (81)–(82). (b) For convergent power series $f(A)=\sum a_nA^n$, $g(A)=\sum b_nA^n$: $\delta_{f(A)g(A)}=\delta_{g(A)}(f(A)-\delta_{f(A)})+g(A)\delta_{f(A)}$ (83). (c) For such $g$: $\delta_{Ag(A)}=\delta_{g(A)}(A-\delta_A)+g(A)\delta_A$ (84).
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; the identities are algebraic
--   - encoding: an operator A inside a hyperoperator expression (e.g. 2A − δ_A, (A − δ_A)^n) → left multiplication L_A = lmul A : 𝔸 →L 𝔸 (so A − δ_A is right multiplication R_A); δ_A = ad A = L_A − R_A; reason: Sect. 5 convention (p. 11: hyperoperators act on dA); no instance changes
--   - generalization: (81) for X = f(A), Y = g(A) → (81) for arbitrary X, Y ∈ 𝔸; reason: the proof (82) never uses that X, Y are functions of A; specializes to the paper's case
--   - generalization: analytic f, g (80) → coefficient sequences whose series converge at A; reason: as in Eqs. (76)–(79): convergence at A suffices
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (81)–(84), p. 12

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

namespace ExpProductFormula

/-- Eqs. (81)–(84) (arXiv:math-ph/0506007v1, p. 12). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ`, `L_X` left multiplication and `δ_X = [X, ·]` as hyperoperators.
(a) (Eqs. (81)–(82)) `δ_{XY} = X δ_Y + Y δ_X − δ_Y δ_X` (i.e. `L_X δ_Y + L_Y δ_X − δ_Y δ_X`) for
all `X, Y ∈ 𝔸`, in particular for `X = f(A)`, `Y = g(A)`.
(b) (Eq. (83)) For analytic `f(A) = ∑ aₙAⁿ`, `g(A) = ∑ bₙAⁿ` with Taylor series convergent at `A`:
`δ_{f(A)g(A)} = δ_{g(A)} (f(A) − δ_{f(A)}) + g(A) δ_{f(A)}`.
(c) (Eq. (84)) For such `g`: `δ_{A g(A)} = δ_{g(A)} (A − δ_A) + g(A) δ_A`. -/
theorem eq_81_84 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    (∀ X Y : 𝔸,
      ad 𝕜 (X * Y) = lmul 𝕜 X * ad 𝕜 Y + lmul 𝕜 Y * ad 𝕜 X - ad 𝕜 Y * ad 𝕜 X) ∧
    (∀ a b : ℕ → 𝕜, Summable (fun n => a n • A ^ n) → Summable (fun n => b n • A ^ n) →
      ad 𝕜 (powSeries 𝕜 a A * powSeries 𝕜 b A) =
        ad 𝕜 (powSeries 𝕜 b A) * (lmul 𝕜 (powSeries 𝕜 a A) - ad 𝕜 (powSeries 𝕜 a A)) +
          lmul 𝕜 (powSeries 𝕜 b A) * ad 𝕜 (powSeries 𝕜 a A)) ∧
    ∀ b : ℕ → 𝕜, Summable (fun n => b n • A ^ n) →
      ad 𝕜 (A * powSeries 𝕜 b A) =
        ad 𝕜 (powSeries 𝕜 b A) * (lmul 𝕜 A - ad 𝕜 A) + lmul 𝕜 (powSeries 𝕜 b A) * ad 𝕜 A := by sorry

end ExpProductFormula
