-- Prove2me | Theorems.hex_ca.hex_00.Thm_ExpProductFormula_eq_94_95
-- name    : ExpProductFormula.eq_94_95
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:38.081083+00:00
-- url     : https://prove2.me/theorems/ca008abc-e619-5658-a51c-de1f1f8f5c03
-- title:
--   Eqs. (94)–(95): d(Aⁿ)/dA = (Aⁿ − (A − δ_A)ⁿ)/δ_A = δ_{Aⁿ}/δ_A as a cancelled polynomial
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$, $A\in\mathbb A$, $n\ge0$, and $D=\sum_{j=1}^nA^{j-1}(A-\delta_A)^{n-j}$ (hyperoperators, $A$ meaning $L_A$). (a) $D$ is the Fréchet derivative of $X\mapsto X^n$ at $A$; (b) $D\,dA=\sum_{j=1}^nA^{j-1}(dA)A^{n-j}$ (95); (c) $\delta_AD=A^n-(A-\delta_A)^n=\delta_{A^n}$ and $D\delta_A=\delta_AD$: $D$ is the quotient $(A^n-(A-\delta_A)^n)/\delta_A=\delta_{A^n}/\delta_A$ of (94), with $\delta_A$ cancelled.
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; derivatives are 𝕜-Fréchet derivatives
--   - encoding: an operator A inside a hyperoperator expression (e.g. 2A − δ_A, (A − δ_A)^n) → left multiplication L_A = lmul A : 𝔸 →L 𝔸 (so A − δ_A is right multiplication R_A); δ_A = ad A = L_A − R_A; reason: Sect. 5 convention (p. 11: hyperoperators act on dA); no instance changes
--   - encoding: the quotient by δ_A ("does not claim that the inverse of δ_A is well-defined", p. 13) → the explicit polynomial D with δ_A D = numerator; reason: p. 13: the denominator is cancelled when the numerator is expanded
--   - reading: operator differential (70) → Fréchet derivative; reason: norm convergence uniform in dA (p. 11)
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (94)–(95), p. 13

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

namespace ExpProductFormula

/-- Eqs. (94)–(95) (arXiv:math-ph/0506007v1, p. 13). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ`, `L_A` left multiplication and `δ_A = [A, ·]`, and `n ≥ 0`. The operator
differential of `A ↦ Aⁿ` is the hyperoperator
`d(Aⁿ)/dA = (Aⁿ − (A − δ_A)ⁿ)/δ_A = δ_{Aⁿ}/δ_A`, where the quotient is the polynomial
`∑_{j=1}^{n} A^{j−1} (A − δ_A)^{n−j}` obtained by cancelling `δ_A` in the numerator:
(a) `X ↦ Xⁿ` has Fréchet derivative `D = ∑_{j=1}^{n} L_A^{j−1} (L_A − δ_A)^{n−j}` at `A`;
(b) `D dA = ∑_{j=1}^{n} A^{j−1} (dA) A^{n−j}` for every `dA` (Eq. (95));
(c) `δ_A D = Aⁿ − (A − δ_A)ⁿ = δ_{Aⁿ}`, and `D δ_A = δ_A D` (the cancellation). -/
theorem eq_94_95 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (n : ℕ) :
    HasFDerivAt (fun X : 𝔸 => X ^ n)
      (∑ j ∈ Finset.range n, lmul 𝕜 A ^ j * (lmul 𝕜 A - ad 𝕜 A) ^ (n - 1 - j)) A ∧
    (∀ D : 𝔸, (∑ j ∈ Finset.range n, lmul 𝕜 A ^ j * (lmul 𝕜 A - ad 𝕜 A) ^ (n - 1 - j)) D =
      ∑ j ∈ Finset.range n, A ^ j * D * A ^ (n - 1 - j)) ∧
    ad 𝕜 A * (∑ j ∈ Finset.range n, lmul 𝕜 A ^ j * (lmul 𝕜 A - ad 𝕜 A) ^ (n - 1 - j)) =
      lmul 𝕜 A ^ n - (lmul 𝕜 A - ad 𝕜 A) ^ n ∧
    lmul 𝕜 A ^ n - (lmul 𝕜 A - ad 𝕜 A) ^ n = ad 𝕜 (A ^ n) ∧
    (∑ j ∈ Finset.range n, lmul 𝕜 A ^ j * (lmul 𝕜 A - ad 𝕜 A) ^ (n - 1 - j)) * ad 𝕜 A =
      ad 𝕜 A * (∑ j ∈ Finset.range n, lmul 𝕜 A ^ j * (lmul 𝕜 A - ad 𝕜 A) ^ (n - 1 - j)) := by sorry

end ExpProductFormula
