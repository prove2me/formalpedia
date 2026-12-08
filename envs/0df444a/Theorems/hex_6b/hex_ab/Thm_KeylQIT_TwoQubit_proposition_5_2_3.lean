-- Prove2me | Theorems.hex_6b.hex_ab.Thm_KeylQIT_TwoQubit_proposition_5_2_3
-- name    : KeylQIT.TwoQubit.proposition_5_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:57.309837+00:00
-- url     : https://prove2.me/theorems/6babb75f-3e3c-5a25-803b-05f40cbf4138
-- title:
--   Proposition 5.2.3 — the relative entropy of entanglement of a Bell diagonal state with highest eigenvalue $\lambda$ is $1-H(\lambda)$ for $\lambda>1/2$ and $0$ for $\lambda\le1/2$
-- statement:
--   Let $\rho$ be a Bell diagonal two-qubit state with highest eigenvalue $\lambda$. Its relative entropy of entanglement $E_R(\rho)=\inf_{\sigma\in\mathcal D}S(\rho|\sigma)$ (Eq. (5.14), infimum over separable states) is $E_R(\rho)=1-H(\lambda)$ if $\lambda>1/2$ and $E_R(\rho)=0$ if $\lambda\le1/2$ (Eq. (5.29)), with $H$ the binary entropy in bits. Both cases are stated.
--
--   Differences from the source:
--   - encoding: states on finite dimensional Hilbert spaces H ⊗ K (H = ℂ², resp. ℂ^d) → complex matrices indexed by finite types (Fin 2 × Fin 2, resp. ι × ι with d = card ι); a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); vectors are EuclideanSpace elements; reason: finite dimension; same instances
--   - reading: S(ρ|σ) = tr(ρ log₂ ρ − ρ log₂ σ) (5.14), value off supp ρ ⊆ supp σ not stated → relativeEntropy ρ σ = Re tr(ρ log₂ ρ − ρ log₂ σ) if ker σ ⊆ ker ρ, else ⊤ (in EReal); E_R = iInf over separable σ in EReal; reason: standard convention for the relative entropy; the infimum is finite since the maximally mixed state is separable, so E_R is the book's value
--   - encoding: entangled = not separable, separable: ρ = Σ_j λ_j ρ_j^(1) ⊗ ρ_j^(2) with states ρ_j^(k), λ_j > 0 (Definition 2.2.5) → ¬ QAlgorithms.Entanglement.IsSeparableDensity ρ (finite convex combination, weights w_j ≥ 0, Σ w_j = 1, density matrices on each factor); reason: zero-weight terms can be dropped and Σ λ_j = tr ρ = 1, so both define the same set of states
--   - reading: Φ₀ = ½(|11⟩ + |00⟩), Φ_j = i(1 ⊗ σ_j)Φ₀ (3.3), p. 24, said on the same page to form an orthonormal basis → Φ₀ = (|11⟩ + |00⟩)/√2, Φ_j = i(1 ⊗ σ_j)Φ₀; reason: ½ gives norm 1/√2, contradicting the orthonormality stated on p. 24; Bell diagonal states are defined there by their eigenvectors Φ_j, which fixes the same class of states under either prefactor
--   - encoding: Bell diagonal state: a density matrix with eigenvectors Φ_j and eigenvalues 0 ≤ λ_j ≤ 1, Σ λ_j = 1 (p. 24), i.e. ρ = Σ_j λ_j |Φ_j⟩⟨Φ_j| → IsBellDiagonal ρ: IsDensityMatrix ρ and ρ = Σ_j w_j |Φ_j⟩⟨Φ_j| for some real w; reason: positivity and trace one force w_j ∈ [0, 1], Σ w_j = 1; same states
--   - encoding: highest eigenvalue λ of ρ → highestEigenvalue ρ = sSup (spectrum ℝ ρ); reason: the real spectrum of a hermitian matrix is its finite nonempty set of eigenvalues; sSup is its maximum
--   - encoding: binary entropy H(x) = −x log₂ x − (1 − x) log₂(1 − x) (5.16) → QAlgorithms.binEntropy2 x = Real.binEntropy x / Real.log 2 (0 log 0 = 0); reason: same function on [0, 1], where every argument in these statements lies
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 5.2.3, p. 70

import Definitions.hex_f8.hex_8b.Def_KeylQIT_TwoQubit_Measures
import Definitions.hex_14.hex_ca.Def_KeylQIT_TwoQubit_Concurrence

open scoped Matrix ComplexOrder

namespace KeylQIT.TwoQubit

/-- **Proposition 5.2.3** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Proposition 5.2.3, p. 70). The relative entropy of entanglement (5.14)
of a Bell diagonal state `ρ` with highest eigenvalue `λ` is `E_R(ρ) = 1 − H(λ)` for `λ > 1/2` and
`E_R(ρ) = 0` for `λ ≤ 1/2`, Eq. (5.29); `H` is the binary entropy in bits (5.16). -/
theorem proposition_5_2_3 (ρ : Matrix Q2 Q2 ℂ) (hρ : IsBellDiagonal ρ) :
    (1 / 2 < highestEigenvalue ρ →
        relEntropyOfEntanglement ρ =
          ((1 - QAlgorithms.binEntropy2 (highestEigenvalue ρ) : ℝ) : EReal)) ∧
      (highestEigenvalue ρ ≤ 1 / 2 → relEntropyOfEntanglement ρ = 0) := by sorry

end KeylQIT.TwoQubit
