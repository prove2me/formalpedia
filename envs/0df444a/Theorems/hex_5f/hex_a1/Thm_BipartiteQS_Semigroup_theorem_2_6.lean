-- Prove2me | Theorems.hex_5f.hex_a1.Thm_BipartiteQS_Semigroup_theorem_2_6
-- name    : BipartiteQS.Semigroup.theorem_2_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:14.988768+00:00
-- url     : https://prove2.me/theorems/5fa18917-9eb6-5b90-8d09-0565bc46ff8f
-- title:
--   Theorem 2.6 — $m_\alpha=\dim(U^\star\otimes U_\alpha)^G=\dim\mathrm{hom}_G(U,U_\alpha)$
-- statement:
--   Let $U$ be a finite-dimensional representation of a group $G$ and $U\cong\bigoplus_\alpha m_\alpha U_\alpha$ its decomposition into pairwise inequivalent finite-dimensional irreducible representations $U_\alpha$ with multiplicities $m_\alpha$. Then for every $\alpha$, $m_\alpha=\dim(U^\star\otimes U_\alpha)^G=\dim\hom_G(U,U_\alpha)$, where $U^\star$ is the dual representation.
--
--   Differences from the source:
--   - encoding: U = ⊕_α m_α U_α, α ranging over irreducible representation classes → an intertwining linear isomorphism U ≃ ∀ α, Fin (m α) → W α onto copies of irreducible σ α, pairwise inequivalent (no Representation.Equiv between σ α and σ β for α ≠ β); reason: the labels α of the thesis are equivalence classes of irreducibles, so distinct labels are inequivalent; this is what makes m_α well defined
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.6, p. 35

import Mathlib
import Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants

set_option autoImplicit false

namespace BipartiteQS.Semigroup

open scoped TensorProduct

/-- **Theorem 2.6** (p. 35). Let `U` be a representation of `G` with decomposition
`U ≅ ⊕_α m_α U_α` into pairwise inequivalent irreducible representations `U_α`. Then
`m_α = dim (U⋆ ⊗ U_α)^G = dim hom_G(U, U_α)`. -/
theorem theorem_2_6 {G : Type} [Group G] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G U)
    {A : Type} (W : A → Type) [∀ α, AddCommGroup (W α)] [∀ α, Module ℂ (W α)]
    [∀ α, FiniteDimensional ℂ (W α)] (σ : ∀ α, Representation ℂ G (W α))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β : A, α ≠ β → IsEmpty ((σ α).Equiv (σ β)))
    (m : A → ℕ) (hdec : IsDecomposition ρ W σ m) (α : A) :
    m α = Module.finrank ℂ (ρ.dual.tprod (σ α)).invariants ∧
      m α = Module.finrank ℂ (homG ρ (σ α)) := by sorry

end BipartiteQS.Semigroup
