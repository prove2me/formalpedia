-- Prove2me | Theorems.hex_d1.hex_57.Thm_RedundancyFreeHam_lemma_6
-- name    : RedundancyFreeHam.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:04.923868+00:00
-- url     : https://prove2.me/theorems/d157d5d3-2194-5de0-9c4e-3e054486aea7
-- title:
--   Lemma 6: $h^{fk}_ih^{fk}_j\ge-(1/\Delta)\|\mathcal P_i^\dagger[\mathcal P_i,h^{fk}_j]\|(h^{fk}_i+h^{fk}_j)$
-- statement:
--   Let $i\ne j$ and let $\Delta>0$ bound the nonzero eigenvalues of $h^{fk}_i(\beta)+h^{fk}_j(\beta)$ from below (for instance the $\Delta$ of Lemma 5). Then, as quadratic forms, for every vector $\psi$
--
--   $$\operatorname{Re}\langle\psi,h^{fk}_ih^{fk}_j\psi\rangle\ge-\frac1\Delta\bigl\|\mathcal P_i(\beta)^\dagger[\mathcal P_i(\beta),h^{fk}_j(\beta)]\bigr\|\,\langle\psi,(h^{fk}_i+h^{fk}_j)\psi\rangle\qquad(82).$$
--
--   Summed over ordered pairs, this bounds the cross terms of $H_{FK}^2$ in the proof of Theorem 3.
--
--   Differences from the source:
--   - reading: the operator inequality h_ih_j ≥ −(1/Δ)‖·‖(h_i + h_j) for the non-Hermitian product h_ih_j → the inequality for the real part of the quadratic form, Re⟨ψ, h_ih_jψ⟩; reason: the proof bounds the lower-right block 'by eq. (81)', which bounds the non-Hermitian 𝒫_i†[𝒫_i, h_j] below by minus its norm, and (83) uses the inequality only through the Hermitian part
--   - generalization: Δ the lower bound of Lemma 5 (for sufficiently small βd) → every Δ > 0 bounding the nonzero eigenvalues of h_i + h_j from below, with no condition on β; reason: the proof uses only this property of Δ; Lemma 5's Δ is one such bound
--   - reading: a graph of degree at most G; H a sum of edge terms with ‖O_{i,j}‖ ≤ 1 → maximum degree at most d (FKAdmissible); Hermitian terms with ‖O_{i,j}‖ ≤ 1; reason: the printed G is the degree d used in every statement of Section VII; Hamiltonian terms are Hermitian
-- source:
--   arXiv:2610.03697v1, Lemma 6, p. 24 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 6, Eq. (82), p. 24)

import Mathlib
import Definitions.hex_a8.hex_20.Def_RedundancyFreeHam_FeiguinKlich

open Matrix

namespace RedundancyFreeHam

/-- **Lemma 6** (arXiv:2610.03697v1, Eq. (82), p. 24). For `i ≠ j` and any `Δ > 0` bounding the
nonzero eigenvalues of `h^fk_i(β) + h^fk_j(β)` from below (such as the `Δ` of Lemma 5),
`h^fk_i h^fk_j ≥ −(1/Δ) ‖𝒫_i(β)†[𝒫_i(β), h^fk_j(β)]‖ (h^fk_i + h^fk_j)` in the sense of quadratic
forms: for every vector `ψ`,
`Re⟨ψ, h_i h_j ψ⟩ ≥ −(1/Δ) ‖𝒫_i†[𝒫_i, h_j]‖ ⟨ψ, (h_i + h_j) ψ⟩`. -/
theorem lemma_6 (n D d : ℕ) (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (hadm : FKAdmissible G d O)
    (β : ℝ) (i j : Fin n) (hij : i ≠ j) (Δ : ℝ) (hΔ : 0 < Δ)
    (hspec : ∀ μ ∈ spectrum ℂ (fkH G O β i + fkH G O β j), μ ≠ 0 → Δ ≤ μ.re)
    (ψ : (Fin n → Fin D) × (Fin n → Fin D) → ℂ) :
    -(1 / Δ) * opNorm ((fkP G O β i)ᴴ * (fkP G O β i * fkH G O β j - fkH G O β j * fkP G O β i)) *
        (star ψ ⬝ᵥ ((fkH G O β i + fkH G O β j) *ᵥ ψ)).re ≤
      (star ψ ⬝ᵥ ((fkH G O β i * fkH G O β j) *ᵥ ψ)).re := by sorry

end RedundancyFreeHam
