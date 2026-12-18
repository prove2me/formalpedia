-- Prove2me | Theorems.hex_97.hex_b5.Thm_CovariantLearning_lemma_2
-- name    : CovariantLearning.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:02.096948+00:00
-- url     : https://prove2.me/theorems/97b5b7a6-63cc-52ef-8cdc-329844d5cc05
-- title:
--   Lemma 2 — invariant purifications of ρ are exactly (V̄ ⊗ 1)|√ρ⟩⟩, V ∈ U_G(H)
-- statement:
--   **Lemma 2** (G-invariant purification), arXiv:2609.39280v1, p. 10. For a compact group `G`, a continuous unitary representation `U` on `H = ℂ^ι` and every `ρ ∈ S_G(H)`, `Pur_G(ρ) = {(V̄ ⊗ 1_H)|√ρ⟩⟩ : V ∈ U_G(H)}`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
-- source:
--   arXiv:2609.39280v1, Lemma 2, p. 10

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 2** (G-invariant purification), arXiv:2609.39280v1, p. 10. For a compact group `G`,
a continuous unitary representation `U` on `H = ℂ^ι` and every `ρ ∈ S_G(H)`,
`Pur_G(ρ) = {(V̄ ⊗ 1_H)|√ρ⟩⟩ : V ∈ U_G(H)}`. -/
theorem lemma_2 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : G →* UMat ι) (hU : Continuous fun g => rm U g) (ρ : Matrix ι ι ℂ)
    (hρ : ρ ∈ invStates (rm U)) :
    purG (rm U) ρ = {ψ | ∃ V ∈ UG (rm U),
      ψ = (mconj (V : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ canonPur ρ} := by sorry

end CovariantLearning
