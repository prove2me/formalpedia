-- Prove2me | Theorems.hex_b8.hex_71.Thm_BipartiteQS_Semigroup_corollary_2_4
-- name    : BipartiteQS.Semigroup.corollary_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:06.951112+00:00
-- url     : https://prove2.me/theorems/b87180d0-ae12-5392-b246-72f09d1afd8b
-- title:
--   Corollary 2.4 — $|\psi\rangle=\sum_i\langle e_i|\otimes|e_i\rangle$ is $G$-invariant, and the unique invariant up to scalars when $V$ is irreducible
-- statement:
--   Let $V$ be a finite-dimensional representation of a group $G$ and $|e_i\rangle$ a basis of $V$ with dual functionals $\langle e_i|$. Then $|\psi\rangle=\sum_i\langle e_i|\otimes|e_i\rangle$ satisfies $[V(g^{-1})^T\otimes V(g)]|\psi\rangle=|\psi\rangle$ for all $g\in G$. If $V$ is irreducible, every $G$-invariant vector of $V^\star\otimes V$ is a scalar multiple of $|\psi\rangle$.
--
--   Differences from the source:
--   - encoding: ⟨eᵢ| for a basis |eᵢ⟩; V(g⁻¹)ᵀ → the dual basis functional b.coord i; Mathlib's Representation.dual (f ↦ f ∘ V(g⁻¹)); reason: same objects; V⋆(g) = V(g⁻¹)ᵀ is Definition 2.2
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.4, p. 34

import Mathlib
import Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants

set_option autoImplicit false

namespace BipartiteQS.Semigroup

open scoped TensorProduct

/-- **Corollary 2.4** (p. 34). For a representation `V` of `G` and a basis `|eᵢ⟩` of `V`, the
vector `|ψ⟩ = ∑ᵢ ⟨eᵢ| ⊗ |eᵢ⟩` is invariant under `V⋆ ⊗ V`, `[V(g⁻¹)ᵀ ⊗ V(g)] |ψ⟩ = |ψ⟩`; if `V`
is irreducible, every `G`-invariant vector of `V⋆ ⊗ V` is a scalar multiple of `|ψ⟩`. -/
theorem corollary_2_4 {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) :
    (∀ g : G, (ρ.dual.tprod ρ) g (canonicalVec b) = canonicalVec b) ∧
      (ρ.IsIrreducible →
        ∀ x ∈ (ρ.dual.tprod ρ).invariants, ∃ c : ℂ, x = c • canonicalVec b) := by sorry

end BipartiteQS.Semigroup
