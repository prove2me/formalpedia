-- Prove2me | Theorems.hex_75.hex_cc.Thm_KeylQIT_TwoQubit_theorem_5_2_2
-- name    : KeylQIT.TwoQubit.theorem_5_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:55.720157+00:00
-- url     : https://prove2.me/theorems/75cc5070-214d-58f2-84c4-32537d189334
-- title:
--   Theorem 5.2.2 (Wootters formula) — the entanglement of formation of every two-qubit state is $E_F(\rho)=H\big(\tfrac12(1+\sqrt{1-C(\rho)^2})\big)$
-- statement:
--   For every state $\rho$ of a two-qubit system ($H\otimes H$, $H=\mathbb C^2$), the entanglement of formation is $E_F(\rho)=H\big(\tfrac12(1+\sqrt{1-C(\rho)^2})\big)$ (Eq. (5.28)), where $C(\rho)=\max(0,\lambda_1-\lambda_2-\lambda_3-\lambda_4)$ is the concurrence of Eq. (5.27) ($\lambda_j$ the eigenvalues of $R=\sqrt{\sqrt\rho\,\Xi\rho\Xi\sqrt\rho}$ in decreasing order) and $H$ is the binary entropy (5.16) in bits.
--
--   Differences from the source:
--   - encoding: states on finite dimensional Hilbert spaces H ⊗ K (H = ℂ², resp. ℂ^d) → complex matrices indexed by finite types (Fin 2 × Fin 2, resp. ι × ι with d = card ι); a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); vectors are EuclideanSpace elements; reason: finite dimension; same instances
--   - reading: E_vN(ψ) = −tr(tr_H ρ ln tr_H ρ) printed with the natural logarithm in (5.3), p. 62 → E_vN in bits (−tr σ log₂ σ, σ = tr_H |ψ⟩⟨ψ|); reason: the book is inconsistent: (5.14)–(5.16), (5.24), (5.28), (5.39), (5.43) and Figures 5.1–5.3 use log₂ (E_F = 1 for a Bell state; E_F(ψ) = H(…) with H in bits in (5.15)); the stated formulas hold only in base 2
--   - encoding: E_F(ρ) = inf over decompositions ρ = Σ_j p_j |ψ_j⟩⟨ψ_j| into a convex sum of pure states (5.13) → real sInf of {Σ_j p_j E_vN(ψ_j)} over finite families (p_j ≥ 0, Σ p_j = 1, ‖ψ_j‖ = 1, ρ = Σ_j p_j |ψ_j⟩⟨ψ_j|); reason: for a density matrix the set is nonempty (spectral decomposition) and bounded below by 0, so the real infimum is the book's; attainment is not assumed
--   - encoding: C(ρ) = max(0, 2λ₁ − tr R) = max(0, λ₁ − λ₂ − λ₃ − λ₄), λ_j the eigenvalues of R = √(√ρ ΞρΞ √ρ), λ₁ the biggest (5.26), (5.27) → concurrence ρ = max 0 (2 · sSup (spectrum ℝ R) − Re tr R), R = cfc √ (cfc √ ρ · spinFlip ρ · cfc √ ρ); reason: first form of (5.27); the square roots are the functional calculus of positive semidefinite matrices; same value
--   - encoding: ΞρΞ with the antiunitary Ξ = ξ ⊗ ξ, ξφ = σ₂ φ̄ → spinFlip ρ = (σ₂ ⊗ σ₂) ρ̄ (σ₂ ⊗ σ₂), ρ̄ the entrywise conjugate; reason: Ξψ = (σ₂ ⊗ σ₂)ψ̄ and conj(σ₂ ⊗ σ₂) = σ₂ ⊗ σ₂, so the two operators coincide
--   - encoding: binary entropy H(x) = −x log₂ x − (1 − x) log₂(1 − x) (5.16) → QAlgorithms.binEntropy2 x = Real.binEntropy x / Real.log 2 (0 log 0 = 0); reason: same function on [0, 1], where every argument in these statements lies
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 5.2.2, p. 69

import Definitions.hex_f8.hex_8b.Def_KeylQIT_TwoQubit_Measures
import Definitions.hex_14.hex_ca.Def_KeylQIT_TwoQubit_Concurrence

open scoped Matrix ComplexOrder

namespace KeylQIT.TwoQubit

/-- **Theorem 5.2.2 (Wootters formula)** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 5.2.2, p. 69). The entanglement of formation of a two-qubit
system (`H ⊗ H`, `H = ℂ²`) in a state `ρ` is
`E_F(ρ) = H((1 + √(1 − C(ρ)²))/2)`, Eq. (5.28), where `C(ρ) = max(0, 2λ₁ − tr R)` is the
concurrence (5.27), `λ₁` the biggest eigenvalue of `R = √(√ρ ΞρΞ √ρ)` (5.26), and `H` is the binary
entropy in bits (5.16). `E_F` (5.13) is the infimum of `Σ_j p_j E_vN(ψ_j)` over all finite
pure-state decompositions, with `E_vN` the reduced von Neumann entropy in bits. -/
theorem theorem_5_2_2 (ρ : Matrix Q2 Q2 ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    entanglementOfFormation ρ =
      QAlgorithms.binEntropy2 ((1 + Real.sqrt (1 - concurrence ρ ^ 2)) / 2) := by sorry

end KeylQIT.TwoQubit
