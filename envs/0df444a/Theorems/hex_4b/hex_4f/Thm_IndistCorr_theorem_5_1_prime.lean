-- Prove2me | Theorems.hex_4b.hex_4f.Thm_IndistCorr_theorem_5_1_prime
-- name    : IndistCorr.theorem_5_1_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:00.071663+00:00
-- url     : https://prove2.me/theorems/4b4f5d41-6088-5f6a-bf62-a0893936c081
-- title:
--   Theorem 5.1': a bosonic mixed state on $S(\mathbb C^2\otimes\mathbb C^2)$ has Slater number 1 iff $|c_1|\le\sum_{i\ge2}|c_i|$
-- statement:
--   Let the bosonic mixed state $\rho$ acting in $S(\mathbb C^2\otimes\mathbb C^2)$ have spectral decomposition $\rho=\sum_{i=1}^r|\Psi_i\rangle\langle\Psi_i|$, $r$ the rank of $\rho$, with $\langle\Psi_i|\Psi_j\rangle=\lambda_i\delta_{ij}$ ($\lambda_i\ne0$). Let $|\Psi_i\rangle=\sum_{a,b}v^i_{ab}b^\dagger_ab^\dagger_b|\Omega\rangle$ and let $C=UC_dU^T$ ($U$ unitary, $C_d=\operatorname{diag}[c_1,\dots,c_r]$, $|c_1|\ge\dots\ge|c_r|$) be the complex symmetric matrix
--   $$C_{ij}=\sum_{abcd}\varepsilon_{ac}\varepsilon_{bd}v^i_{ab}v^j_{cd}\qquad(83)$$
--   ($\varepsilon_{01}=-\varepsilon_{10}=1$, $\varepsilon_{aa}=0$). Then $\rho$ has Slater number $1$ if and only if $|c_1|\le\sum_{i=2}^r|c_i|$ (84).
--
--   Differences from the source:
--   - encoding: ρ on S(ℂ²⊗ℂ²) and |Ψᵢ⟩ written with creation operators → vectors of ℂ^K⊗ℂ^K (first quantization f†ᵢf†ⱼ|0⟩ ↦ (|ij⟩−|ji⟩)/√2, b†ᵢb†ⱼ|0⟩ ↦ (|ij⟩+|ji⟩)/√2) and operators supported on the antisymmetric / symmetric subspace; reason: isometric identification of the two-particle Fock sector; same inner products and states
--   - encoding: spectral decomposition ρ = Σᵢ|Ψᵢ⟩⟨Ψᵢ|, ⟨Ψᵢ|Ψⱼ⟩ = λᵢδᵢⱼ, λᵢ ≠ 0, r = rank ρ → Ψᵢ nonzero, mutually orthogonal, ρ = Σᵢ |Ψᵢ⟩⟨Ψᵢ|; reason: these make Ψᵢ eigenvectors with eigenvalues λᵢ = ‖Ψᵢ‖² > 0 and r = rank ρ
--   - encoding: |Ψᵢ⟩ = Σ vⁱ_ab b†ₐb†_b|Ω⟩ "in some basis" → the fixed standard basis, vⁱ = Ψᵢ/√2; reason: the statement quantifies over every ρ, so every choice of basis is an instance
--   - encoding: C = U diag(c) Uᵀ with |c₁| ≥ … ≥ |c_r| and the test |c₁| ≤ Σ_{i≥2}|cᵢ| → for every such factorization (U unitary, i ↦ |cᵢ| antitone), ‖c i₀‖ ≤ Σ_{i≠i₀}‖cᵢ‖ at the first index i₀; reason: the |cᵢ| are the singular values of C, independent of the factorization
--   - encoding: "Slater number 1" → ρ ∈ SlB 2 1; reason: Definition 5.1': Sl₁ = convex combinations of |e,e⟩⟨e,e|
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Theorem 5.1', p. 31 (PDF 31)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Theorem 5.1'** (arXiv:quant-ph/0203060v1, p. 31). Let `ρ` be a bosonic mixed state on
`S(ℂ²⊗ℂ²)` with spectral decomposition `ρ = Σᵢ |Ψᵢ⟩⟨Ψᵢ|` (`⟨Ψᵢ|Ψⱼ⟩ = λᵢ δᵢⱼ`, `λᵢ > 0`),
`|Ψᵢ⟩ = Σₐ_b vⁱₐ_b b†ₐ b†_b|Ω⟩`, and let `C = U diag(c₁,…,c_r) Uᵀ` (`U` unitary,
`|c₁| ≥ … ≥ |c_r|`) be the complex symmetric matrix `Cᵢⱼ = Σ_{abcd} ε_{ac} ε_{bd} vⁱₐ_b vʲ_cd`
(83) (`ε₀₁ = −ε₁₀ = 1`). Then `ρ` has Slater number `1` if and only if `|c₁| ≤ Σ_{i≥2} |cᵢ|` (84). -/
theorem theorem_5_1_prime (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsBosonicState ρ)
    (r : ℕ) (Ψ : Fin r → Fin 2 × Fin 2 → ℂ) (hΨ : ∀ i, Ψ i ≠ 0)
    (horth : ∀ i j, i ≠ j → star (Ψ i) ⬝ᵥ Ψ j = 0) (hdec : ρ = ∑ i, proj (Ψ i))
    (U : Matrix (Fin r) (Fin r) ℂ) (hU : U ∈ unitaryGroup (Fin r) ℂ) (c : Fin r → ℂ)
    (hC : (Matrix.of fun i j : Fin r => ∑ a : Fin 2, ∑ b : Fin 2, ∑ c' : Fin 2, ∑ d : Fin 2,
        (levi ![a, c'] : ℂ) * (levi ![b, d] : ℂ) * (Ψ i (a, b) / (Real.sqrt 2 : ℂ)) *
          (Ψ j (c', d) / (Real.sqrt 2 : ℂ))) = U * diagonal c * Uᵀ)
    (hc : Antitone (fun i => ‖c i‖)) :
    ρ ∈ SlB 2 1 ↔ ∀ i₀ : Fin r, i₀.1 = 0 → ‖c i₀‖ ≤ ∑ i ∈ Finset.univ.erase i₀, ‖c i‖ := by sorry

end IndistCorr
