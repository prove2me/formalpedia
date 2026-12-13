-- Prove2me | Theorems.hex_be.hex_2d.Thm_TwoQubitBinegativity_footnote_16
-- name    : TwoQubitBinegativity.footnote_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:41.655012+00:00
-- url     : https://prove2.me/theorems/be2d1760-33ec-5b70-a81a-b2f7b4cbbe22
-- title:
--   Footnote [16] — $\operatorname{Tr}CC^*\ge2$ for $C=H_1H_2$ with $H_1,H_2$ positive definite of determinant one
-- statement:
--   Let $H_1,H_2$ be $2\times2$ complex positive definite matrices with $\det H_1=\det H_2=1$, and let $C=H_1H_2$. Let $C^*$ denote the entrywise complex conjugate of $C$ (not its adjoint). Then $\operatorname{Tr}CC^*$ is real and
--   $$\operatorname{Tr}CC^*\ \ge\ 2 .$$
--
--   Differences from the source:
--   - reading: det H̃₂ = 1 with H̃₂ = σ₂H₂*σ₂ (p. 3) → det H₂ = 1; reason: det H̃₂ = conj(det H₂) = det H₂ for a positive definite (Hermitian) H₂, so the two conditions coincide
--   - reading: Tr CC* ≥ 2 (an inequality between complex numbers) → Im Tr CC* = 0 and Re Tr CC* ≥ 2; reason: the footnote's computation shows Tr CC* = |α−δ*|² + (β+β*)(γ+γ*) + 2 is real; the Lean states the realness explicitly
-- source:
--   S. Ishizaka, Binegativity and geometry of entangled states in two qubits, arXiv:quant-ph/0308056v3, Footnote [16] (Tr CC* ≥ 2), p. 3 (proof in footnote [16], p. 5)

import Mathlib

open scoped Matrix ComplexOrder

namespace TwoQubitBinegativity

/-- **Footnote [16]** (arXiv:quant-ph/0308056v3, statement p. 3, proof in footnote [16], p. 5).
Let `H₁`, `H₂` be `2 × 2` complex positive definite matrices with `det H₁ = det H₂ = 1` and
`C = H₁ H₂`. Then `Tr C C*`, where `C*` is the entrywise complex conjugate of `C` (not the
adjoint), is a real number and `Tr C C* ≥ 2`. -/
theorem footnote_16 (H₁ H₂ : Matrix (Fin 2) (Fin 2) ℂ) (h₁ : H₁.PosDef) (h₂ : H₂.PosDef)
    (hd₁ : H₁.det = 1) (hd₂ : H₂.det = 1) :
    ((H₁ * H₂) * (H₁ * H₂).map star).trace.im = 0 ∧
      2 ≤ ((H₁ * H₂) * (H₁ * H₂).map star).trace.re := by sorry

end TwoQubitBinegativity
