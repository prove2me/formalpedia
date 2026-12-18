-- Prove2me | Theorems.hex_4d.hex_45.Thm_SwapSchur_lemma_4
-- name    : SwapSchur.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.421183+00:00
-- url     : https://prove2.me/theorems/4d45cee3-54ac-5d13-8b5f-71921446090e
-- title:
--   Lemma 4: |ϕ_λ⟩ lies in the λ-isotypic component and is a product vector |ψ_λ⟩ ⊗ |η_λ⟩ in Q^d_λ ⊗ P_λ
-- statement:
--   The representative state $|\phi_\lambda\rangle$ lies in the $\lambda$-isotypic component, and it is unentangled with respect to $Q^d_\lambda\otimes P_\lambda$, $|\phi_\lambda\rangle=|\psi_\lambda\rangle\otimes|\eta_\lambda\rangle$ (Eq. (A25)). Basis-free: $\Pi_\lambda|\phi_\lambda\rangle=|\phi_\lambda\rangle$, and the cyclic $S_n$-module $V=\mathrm{span}\{P_\pi|\phi_\lambda\rangle:\pi\in S_n\}$ is irreducible ($V\neq0$ and every $S_n$-invariant subspace of $V$ is $0$ or $V$).
--
--   Differences from the source:
--   - reading: "unentangled w.r.t. the tensor decomposition Q^d_λ ⊗ P_λ" → Π_λϕ_λ = ϕ_λ and span{P_π ϕ_λ} is an irreducible S_n-module; reason: a vector Σ_i q_i ⊗ p_i of Schmidt rank s generates span{q_i} ⊗ P_λ ≅ P_λ^{⊕s}, irreducible iff s = 1; this needs no choice of identification of the isotypic component with Q^d_λ ⊗ P_λ
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 4, p. 24

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 4**, arXiv:2610.02103v1, p. 24. The representative state `|ϕ_λ⟩` is unentangled with
respect to `Q^d_λ ⊗ P_λ`, `|ϕ_λ⟩ = |ψ_λ⟩ ⊗ |η_λ⟩` (Eq. (A25)). Basis-free form: `|ϕ_λ⟩` lies in the
`λ`-isotypic component, and the cyclic `S_n`-module `V = span{P_π |ϕ_λ⟩ : π ∈ S_n}` it generates is
irreducible (nonzero, and every `S_n`-invariant subspace of `V` is `0` or `V`). A vector
`Σ_i q_i ⊗ p_i` (Schmidt rank `s`) of `Q^d_λ ⊗ P_λ` generates `span{q_i} ⊗ P_λ ≅ P_λ^{⊕ s}`, which is
irreducible iff `s = 1`. -/
theorem lemma_4 {n d : ℕ} (lam : Partition d n) :
    let φ : Vec n d := repState n d lam.val
    let V : Submodule ℂ (Vec n d) :=
      Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) => P n d π *ᵥ φ)
    isotypicProjector lam *ᵥ φ = φ ∧ V ≠ ⊥ ∧
    ∀ W : Submodule ℂ (Vec n d), W ≤ V →
      (∀ π : Equiv.Perm (Fin n), ∀ w ∈ W, P n d π *ᵥ w ∈ W) → W = ⊥ ∨ W = V := by sorry

end SwapSchur
