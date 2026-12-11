-- Prove2me | Theorems.hex_49.hex_d2.Thm_DaviesMFHeis_observation_B_5
-- name    : DaviesMFHeis.observation_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:56.57903+00:00
-- url     : https://prove2.me/theorems/49d22c3b-8e0b-5d38-b678-6ff2a1a2c848
-- title:
--   Observation B.5 — per-site Pauli generators are $SU(2)$ intertwiners and $\sum_i\mathcal L_{S_i}$ is an $S_n$ intertwiner, for any symmetric $\tilde H$
-- statement:
--   **Observation B.5.** Let $\tilde H$ be a Hermitian operator on $n$ qubits and $\gamma$ a weight; Davies generators below are those of $\tilde H$ (Definition 2.5).
--
--   1. If $\tilde H$ commutes with $U^{\otimes n}$ ($U\in SU(2)$), then for each site $i$ the generator $\mathcal L_{S^X_i}+\mathcal L_{S^Y_i}+\mathcal L_{S^Z_i}$ commutes with $\Delta_U$.
--   2. If $\tilde H$ commutes with the permutation operator $\sigma$, then for every single-site jump $S\in B(\mathbb C^2)$ the generator $\sum_{i=1}^n\mathcal L_{S_i}$ commutes with $\tilde\Delta_\sigma$.
--   3. Consequently the single-site Pauli generator $\sum_i\sum_\alpha\mathcal L_{S^\alpha_i}$ commutes with $\Delta_U$ for every such $U$, and with $\tilde\Delta_\sigma$ for every such $\sigma$: it is an intertwiner for every group ($SU(2)$, $S_n$, or a subgroup) of symmetries of $\tilde H$.
--
--   Differences from the source:
--   - reading: (i), (ii) 'as a corollary of the proof' with the Hamiltonian left implicit → the Hamiltonian H̃ is explicit and is assumed to commute with the symmetry used (U^{⊗n} or σ); reason: Proposition B.2 needs [H̃, R_g] = 0 and the closing sentence of the observation names this hypothesis
--   - generalization: a symmetry group G (SU(2), S_n or a subgroup) of H̃, weight γ_M → pointwise: for each U (resp. σ) commuting with H̃; any real weight γ; reason: pointwise statements imply the group statements for every subgroup; γ_M is a special weight
--   - encoding: (U^{⊗n}σ) X (U^{⊗n}σ)^{−1} → MFHeisGibbs.Delta U σ X = (U^{⊗n}σ) X (U^{⊗n}σ)†; reason: U^{⊗n}σ is unitary, so its inverse is its adjoint
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Observation B.5, p. 32

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Observation B.5** (p. 32). For a Hermitian `H̃` and any weight `γ`:
(i) if `H̃` commutes with `U^{⊗n}`, each per-site generator `L_{S^X_i} + L_{S^Y_i} + L_{S^Z_i}`
commutes with `Δ_U`; (ii) if `H̃` commutes with the permutation operator `σ`, then for any single-site
jump `S ∈ B(ℂ²)` the generator `∑_i L_{S_i}` commutes with `Δ̃_σ`; consequently the single-site Pauli
generator is an intertwiner for every such `U` (resp. `σ`), hence for every subgroup of symmetries of
`H̃`. -/
theorem observation_B_5 (n : ℕ) (Ht : Op n) (hHt : Ht.IsHermitian) (γ : ℝ → ℝ) :
    (∀ U : Matrix.specialUnitaryGroup Bool ℂ,
      Ht * tensorPow n (U : Matrix Bool Bool ℂ) = tensorPow n (U : Matrix Bool Bool ℂ) * Ht →
      ∀ i : Fin n, ∀ X : Op n,
        daviesGen hHt γ (fun α : Fin 3 => spinAt i α) (Delta (U : Matrix Bool Bool ℂ) 1 X) =
          Delta (U : Matrix Bool Bool ℂ) 1 (daviesGen hHt γ (fun α : Fin 3 => spinAt i α) X)) ∧
    (∀ σ : Equiv.Perm (Fin n), Ht * permU σ = permU σ * Ht →
      ∀ S : Matrix Bool Bool ℂ, ∀ X : Op n,
        daviesGen hHt γ (fun i : Fin n => siteOp i S) (Delta 1 σ X) =
          Delta 1 σ (daviesGen hHt γ (fun i : Fin n => siteOp i S) X)) ∧
    (∀ U : Matrix.specialUnitaryGroup Bool ℂ,
      Ht * tensorPow n (U : Matrix Bool Bool ℂ) = tensorPow n (U : Matrix Bool Bool ℂ) * Ht →
      ∀ X : Op n,
        daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2)
            (Delta (U : Matrix Bool Bool ℂ) 1 X) =
          Delta (U : Matrix Bool Bool ℂ) 1
            (daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) X)) ∧
    (∀ σ : Equiv.Perm (Fin n), Ht * permU σ = permU σ * Ht →
      ∀ X : Op n,
        daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) (Delta 1 σ X) =
          Delta 1 σ (daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) X)) := by sorry

end DaviesMFHeis
