-- Prove2me | Theorems.hex_da.hex_50.Thm_ExpProductFormula_eq_92
-- name    : ExpProductFormula.eq_92
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:24.859664+00:00
-- url     : https://prove2.me/theorems/da508f8a-8432-553f-b4b0-fcbe8f2c66aa
-- title:
--   Eq. (92): e^{δ_A}e^{δ_B} = e^{δ_Φ} if e^Ae^B = e^Φ
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$ and $A,B,\Phi\in\mathbb A$ with $e^Ae^B=e^\Phi$. Then $e^{\delta_A}e^{\delta_B}=e^{\delta_\Phi}$ in the Banach algebra of hyperoperators.
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; the statement is algebraic
--   - encoding: e^{δ_A} as a formal series → NormedSpace.exp in 𝔸 →L[𝕜] 𝔸; reason: same value
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (92), p. 13

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace

namespace ExpProductFormula

/-- Eq. (92) (arXiv:math-ph/0506007v1, p. 13). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ` and `δ_X = [X, ·]`. If `e^A e^B = e^Φ`, then `e^{δ_A} e^{δ_B} = e^{δ_Φ}` in the
Banach algebra of hyperoperators `𝔸 →L[𝕜] 𝔸`. -/
theorem eq_92 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A B Φ : 𝔸) (h : exp A * exp B = exp Φ) :
    exp (ad 𝕜 A) * exp (ad 𝕜 B) = exp (ad 𝕜 Φ) := by sorry

end ExpProductFormula
