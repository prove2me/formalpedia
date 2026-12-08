-- Prove2me | Theorems.hex_97.hex_57.Thm_WSSRobust_lemma_2
-- name    : WSSRobust.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:40.007679+00:00
-- url     : https://prove2.me/theorems/9757a7ff-de6a-52a2-a0ab-95c11564ec63
-- title:
--   Lemma 2 (permutation invariance of weak Schur sampling): $\pi\Pi_\lambda\pi^\dagger=\Pi_\lambda$, block action $1\otimes\sigma_\lambda(\pi)$, invariant outcome law
-- statement:
--   For every permutation $\pi\in S_n$ (acting on $(\mathbb C^d)^{\otimes n}$ by permuting tensor factors) and every partition $\lambda\vdash n$ with at most $d$ parts:
--
--   1. $\pi\Pi_\lambda\pi^\dagger=\Pi_\lambda$, equivalently $\pi\Pi_\lambda=\Pi_\lambda\pi$ (eq. (6)).
--   2. In the block decomposition the permutation acts on $V_\lambda\otimes M_\lambda$ as $\mathbb 1_{V_\lambda}\otimes\sigma_\lambda(\pi)$, with $\sigma_\lambda$ the irreducible representation of $S_n$ on the Specht module $M_\lambda$ (eq. (7)). Formally, there is a matrix $U$ from $(\mathbb C^d)^{\otimes n}$ to $V_\lambda\otimes M_\lambda$ (orthonormal coordinates) with $UU^\dagger=\mathbb 1$, $U^\dagger U=\Pi_\lambda$ and $U\pi U^\dagger=\mathbb 1_{V_\lambda}\otimes\sigma_\lambda(\pi)$ for all $\pi$.
--   3. $P(\lambda;\pi\omega\pi^\dagger)=P(\lambda;\omega)$ for every state $\omega$ (eq. (8)).
--
--   Differences from the source:
--   - encoding: 'with respect to the block decomposition eq. (2) the permutation acts within each block as 1_{V_λ} ⊗ σ_λ(π)' → ∃ U with U U† = 1, U† U = Π_λ and U P_π U† = 1 ⊗ (matrix of the published spechtRepresentation in an orthonormal basis of spechtSpace λ), V_λ the published schurModule λ; reason: the block identification range Π_λ ≅ V_λ ⊗ M_λ is a unitary in orthonormal coordinates; any choice of basis is absorbed by U
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 2, p. 8

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Lemma 2 (Permutation invariance of weak Schur sampling), arXiv:2610.03582v3, p. 8,
eqs. (6)–(8). For every `π ∈ S_n` (acting by `P_π|x⟩ = |x ∘ π⁻¹⟩`, published
`tensorPermutation`) and every label `λ`:
(6) `P_π Π_λ P_π† = Π_λ`, equivalently `P_π Π_λ = Π_λ P_π`;
(7) on the block `range Π_λ ≅ V_λ ⊗ M_λ` the permutation acts as `1_{V_λ} ⊗ σ_λ(π)`: there is
an isometry `U` from `range Π_λ` onto `V_λ ⊗ M_λ` in orthonormal coordinates (`U U† = 1`,
`U† U = Π_λ`; `V_λ` the published Schur module, `M_λ` the published Specht module, both of
shape `λ`), with `U P_π U† = 1_{V_λ} ⊗ σ_λ(π)` for every `π`, `σ_λ(π)` the matrix of the Specht
action in an orthonormal basis;
(8) `P(λ; P_π ω P_π†) = P(λ; ω)` for every state `ω`. -/
theorem lemma_2 {d n : ℕ} (lam : Partition d n) :
    (∀ π : Equiv.Perm (Fin n),
      tensorPermutation d n π * isotypicProjector lam * (tensorPermutation d n π)ᴴ =
          isotypicProjector lam ∧
        tensorPermutation d n π * isotypicProjector lam =
          isotypicProjector lam * tensorPermutation d n π) ∧
    (∃ U : Matrix (Fin (Module.finrank ℂ (schurModule lam)) ×
        Fin (Module.finrank ℂ (spechtSpace lam))) (Fin n → Fin d) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = isotypicProjector lam ∧
      ∀ π : Equiv.Perm (Fin n),
        U * tensorPermutation d n π * Uᴴ =
          Matrix.kroneckerMap (· * ·)
            (1 : Matrix (Fin (Module.finrank ℂ (schurModule lam)))
              (Fin (Module.finrank ℂ (schurModule lam))) ℂ)
            (LinearMap.toMatrix (stdOrthonormalBasis ℂ (spechtSpace lam)).toBasis
              (stdOrthonormalBasis ℂ (spechtSpace lam)).toBasis (spechtRepresentation lam π))) ∧
    (∀ (π : Equiv.Perm (Fin n)) (ω : Op d n), IsDensityMatrix ω →
      outcomeProb (tensorPermutation d n π * ω * (tensorPermutation d n π)ᴴ) lam =
        outcomeProb ω lam) := by sorry

end WSSRobust
