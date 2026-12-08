-- Prove2me | Theorems.hex_cd.hex_b1.Thm_CovariantLearning_proposition_6
-- name    : CovariantLearning.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:11.490602+00:00
-- url     : https://prove2.me/theorems/cdb1fe81-98f7-5cad-983f-bb6d8168347e
-- title:
--   Proposition 6 — S_G(H) ≅ block-diagonal states by trace-distance-preserving channels; invariant purifications live in K_G, dim K_G = D_st
-- statement:
--   **Proposition 6** (compression and purification dimension), arXiv:2609.39280v1, p. 20. (1) There are channels `C : L(H) → L(⊕_λ M_λ)` and `R : L(⊕_λ M_λ) → L(H)`, depending only on the representation, mapping `S_G(H)` onto the block-diagonal states `⊕_λ ρ_λ` and back, inverse to each other on these families, and preserving trace distance on them. (2) The invariant purifications lie in `K_G = (H̄ ⊗ H)^G` (`G` acting by `Ū ⊗ U`), `dim K_G = D_st = Σ_λ m_λ²`, and the support isometry `J` of Eq. (108) maps `⊕_λ M̄_λ ⊗ M_λ` onto `K_G`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - encoding: "S_G(H) is equivalent to the block-diagonal states through known channels that preserve trace distance"; K_G ≃ ⊕ M̄_λ ⊗ M_λ → channels C, R chosen before the state, C(S_G(H)) = block states, mutually inverse on the two families and trace-distance preserving; K_G as the joint fixed space of Ū(g) ⊗ U(g), dim K_G = D_st = Σ m_λ², Pur_G(ρ) ⊆ K_G, and the support isometry J of Eq. (108) maps onto K_G; reason: explicit rendering of the equivalence and of the isomorphism (via J)
-- source:
--   arXiv:2609.39280v1, Proposition 6, p. 20

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Proposition 6** (compression and purification dimension), arXiv:2609.39280v1, p. 20.
(1) There are channels `C : L(H) → L(⊕_λ M_λ)` and `R : L(⊕_λ M_λ) → L(H)`, depending only on the
representation, mapping `S_G(H)` onto the block-diagonal states `⊕_λ ρ_λ` and back, inverse to each
other on these families, and preserving trace distance on them. (2) The invariant purifications lie
in `K_G = (H̄ ⊗ H)^G` (`G` acting by `Ū ⊗ U`), `dim K_G = D_st = Σ_λ m_λ²`, and the support isometry
`J` of Eq. (108) maps `⊕_λ M̄_λ ⊗ M_λ` onto `K_G`. -/
theorem proposition_6 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : G →* UMat ι) (hU : Continuous fun g => rm U g)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim mult : Λ → ℕ)
    (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ) (T : Matrix (IsoIdx Λ dim mult) ι ℂ)
    (hT : IsIsoDecomp (rm U) Λ dim mult irr T) :
    let blockStates : Set (Matrix (Σ l : Λ, Fin (mult l)) (Σ l : Λ, Fin (mult l)) ℂ) :=
      {σ | IsDensity σ ∧ ∀ a b, a.1 ≠ b.1 → σ a b = 0}
    let KG : Submodule ℂ (ι × ι → ℂ) :=
      ⨅ g : G, LinearMap.ker (Matrix.toLin' (mconj (rm U g) ⊗ₖ rm U g - 1))
    (∃ (C : LMap ι (Σ l : Λ, Fin (mult l))) (R : LMap (Σ l : Λ, Fin (mult l)) ι),
      IsCPTP C ∧ IsCPTP R ∧ C '' invStates (rm U) = blockStates ∧
      (∀ ρ ∈ invStates (rm U), R (C ρ) = ρ) ∧ (∀ σ ∈ blockStates, C (R σ) = σ) ∧
      (∀ ρ ∈ invStates (rm U), ∀ ρ' ∈ invStates (rm U), trDist (C ρ) (C ρ') = trDist ρ ρ') ∧
      (∀ σ ∈ blockStates, ∀ σ' ∈ blockStates, trDist (R σ) (R σ') = trDist σ σ')) ∧
    Module.finrank ℂ KG = Dst (rm U) ∧ Module.finrank ℂ KG = ∑ l, mult l ^ 2 ∧
    (∀ ρ ∈ invStates (rm U), purG (rm U) ρ ⊆ KG) ∧
    IsIsometry (supportIso dim mult T) ∧
    LinearMap.range (Matrix.toLin' (supportIso dim mult T)) = KG := by sorry

end CovariantLearning
