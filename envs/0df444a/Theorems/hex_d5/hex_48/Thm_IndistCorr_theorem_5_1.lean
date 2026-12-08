-- Prove2me | Theorems.hex_d5.hex_48.Thm_IndistCorr_theorem_5_1
-- name    : IndistCorr.theorem_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:11.19151+00:00
-- url     : https://prove2.me/theorems/d5484109-a222-52ff-88bf-715f20f96ea0
-- title:
--   Theorem 5.1: a two-fermion mixed state on $A(\mathbb C^4\otimes\mathbb C^4)$ has Slater number 1 iff $|c_1|\le\sum_{i\ge2}|c_i|$
-- statement:
--   Let the mixed state $\rho$ acting in $A(\mathbb C^4\otimes\mathbb C^4)$ have spectral decomposition $\rho=\sum_{i=1}^r|\Psi_i\rangle\langle\Psi_i|$, $r$ the rank of $\rho$, with eigenvectors normalized as $\langle\Psi_i|\Psi_j\rangle=\lambda_i\delta_{ij}$ ($\lambda_i\ne0$). Let $|\Psi_i\rangle=\sum_{a,b}w^i_{ab}f^\dagger_af^\dagger_b|0\rangle$ and let $C=UC_dU^T$ ($U$ unitary, $C_d=\operatorname{diag}[c_1,\dots,c_r]$, $|c_1|\ge\dots\ge|c_r|$) be the complex symmetric matrix
--   $$C_{ij}=\sum_{abcd}\varepsilon_{abcd}w^i_{ab}w^j_{cd}.\qquad(73)$$
--   Then $\rho$ has Slater number $1$ if and only if $|c_1|\le\sum_{i=2}^r|c_i|$ (74).
--
--   Differences from the source:
--   - encoding: ρ on A(ℂ⁴⊗ℂ⁴) and |Ψᵢ⟩ written with creation operators → vectors of ℂ^K⊗ℂ^K (first quantization f†ᵢf†ⱼ|0⟩ ↦ (|ij⟩−|ji⟩)/√2, b†ᵢb†ⱼ|0⟩ ↦ (|ij⟩+|ji⟩)/√2) and operators supported on the antisymmetric / symmetric subspace; reason: isometric identification of the two-particle Fock sector; same inner products and states
--   - encoding: spectral decomposition ρ = Σᵢ|Ψᵢ⟩⟨Ψᵢ|, ⟨Ψᵢ|Ψⱼ⟩ = λᵢδᵢⱼ, λᵢ ≠ 0, r = rank ρ → Ψᵢ nonzero, mutually orthogonal, ρ = Σᵢ |Ψᵢ⟩⟨Ψᵢ|; reason: these make Ψᵢ eigenvectors with eigenvalues λᵢ = ‖Ψᵢ‖² > 0 and r = rank ρ
--   - encoding: |Ψᵢ⟩ = Σ wⁱ_ab f†ₐf†_b|0⟩ "in some basis" → the fixed standard basis, wⁱ = Ψᵢ/√2; reason: the statement quantifies over every ρ, so every choice of basis is an instance
--   - encoding: C = U diag(c) Uᵀ with |c₁| ≥ … ≥ |c_r| and the test |c₁| ≤ Σ_{i≥2}|cᵢ| → for every such factorization (U unitary, i ↦ |cᵢ| antitone), ‖c i₀‖ ≤ Σ_{i≠i₀}‖cᵢ‖ at the first index i₀; reason: the |cᵢ| are the singular values of C, independent of the factorization
--   - encoding: "Slater number 1" → ρ ∈ SlF 4 1; reason: Definition 5.1: Sl₁ = convex combinations of elementary Slater determinants
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Theorem 5.1, pp. 26-27 (PDF 26-27)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Theorem 5.1** (arXiv:quant-ph/0203060v1, pp. 26-27). Let `ρ` be a mixed state on `A(ℂ⁴⊗ℂ⁴)`
with spectral decomposition `ρ = Σᵢ |Ψᵢ⟩⟨Ψᵢ|` (`⟨Ψᵢ|Ψⱼ⟩ = λᵢ δᵢⱼ`, `λᵢ > 0`, so `r = rank ρ`),
`|Ψᵢ⟩ = Σₐ_b wⁱₐ_b f†ₐ f†_b|0⟩`, and let `C = U diag(c₁,…,c_r) Uᵀ` (`U` unitary,
`|c₁| ≥ … ≥ |c_r|`) be the complex symmetric matrix `Cᵢⱼ = Σ_{abcd} ε_{abcd} wⁱₐ_b wʲ_cd` (73).
Then `ρ` has Slater number `1` if and only if `|c₁| ≤ Σ_{i≥2} |cᵢ|` (74). -/
theorem theorem_5_1 (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (hρ : IsFermionicState ρ)
    (r : ℕ) (Ψ : Fin r → Fin 4 × Fin 4 → ℂ) (hΨ : ∀ i, Ψ i ≠ 0)
    (horth : ∀ i j, i ≠ j → star (Ψ i) ⬝ᵥ Ψ j = 0) (hdec : ρ = ∑ i, proj (Ψ i))
    (U : Matrix (Fin r) (Fin r) ℂ) (hU : U ∈ unitaryGroup (Fin r) ℂ) (c : Fin r → ℂ)
    (hC : (Matrix.of fun i j : Fin r => ∑ a : Fin 4, ∑ b : Fin 4, ∑ c' : Fin 4, ∑ d : Fin 4,
        (levi ![a, b, c', d] : ℂ) * (Ψ i (a, b) / (Real.sqrt 2 : ℂ)) *
          (Ψ j (c', d) / (Real.sqrt 2 : ℂ))) = U * diagonal c * Uᵀ)
    (hc : Antitone (fun i => ‖c i‖)) :
    ρ ∈ SlF 4 1 ↔ ∀ i₀ : Fin r, i₀.1 = 0 → ‖c i₀‖ ≤ ∑ i ∈ Finset.univ.erase i₀, ‖c i‖ := by sorry

end IndistCorr
