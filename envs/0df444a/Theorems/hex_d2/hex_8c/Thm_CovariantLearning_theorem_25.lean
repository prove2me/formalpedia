-- Prove2me | Theorems.hex_d2.hex_8c.Thm_CovariantLearning_theorem_25
-- name    : CovariantLearning.theorem_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:02:18.028491+00:00
-- url     : https://prove2.me/theorems/d28ca0f8-8672-59ea-b9f1-a6502ec63e38
-- title:
--   Theorem 25 — optimal mean squared Choi trace distance for estimating covariant isometries = 1 − λ_max(E_n), attained by a parallel tester
-- statement:
--   **Theorem 25** (optimal mean squared Choi trace distance error of estimating covariant isometries), arXiv:2609.39280v1, p. 64. For every compact `G`, continuous unitary representations `U₁`, `U₂` with `I ≠ 0` (`d₁ ≥ 1`), `W_G ≠ ∅` and every finite query number `n`, the infimum over all `n`-query testers (sequential strategies with outcomes in `W_G`) of `∫_{W_G} dW E[d_tr(ρ_W, ρ_Ŵ)²]` (Haar measure on `W_G`) equals `1 - λ_max(E_n)`, and a parallel tester attains it.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - encoding: the normalized Haar measure on U_G(H) (resp. on W_G) → the (chosen) probability measure concentrated on the subgroup and invariant under its left translations (resp. its image under the multiplicity isometries); reason: it exists and is unique for compact groups, so it is the Haar measure
--   - reading: the Haar measure on W_G and √(M_λ − m_λ) (implicitly W_G ≠ ∅) → hypothesis W_G ≠ ∅ (equivalently m_λ ≤ M_λ for all λ); reason: the paper's objects are only defined when W_G is nonempty; declared in BRIEF.json
--   - reading: inf over quantum testers T (sequential, any memory) with outcomes Ŵ ∈ W_G; "every finite query number n" → inf over all n-slot combs with memory ℂ^r whose outcomes lie in W_G (almost surely for every W ∈ W_G), every n ∈ ℕ including n = 0; values in [0,∞]; reason: footnote 6 assumes outcomes in W_G; n = 0 included as declared in BRIEF.json
--   - reading: a Hilbert space I with d_I = Σ_λ d_λ m_λ (Eq. (125)) appearing as a denominator → hypothesis d₁ = dim I ≥ 1; reason: for I = 0 the normalized Choi states and C_G are undefined (division by d_I = 0); excludes only that degenerate case
-- source:
--   arXiv:2609.39280v1, Theorem 25, p. 64

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 25** (optimal mean squared Choi trace distance error of estimating covariant
isometries), arXiv:2609.39280v1, p. 64. For every compact `G`, continuous unitary representations
`U₁`, `U₂` with `I ≠ 0` (`d₁ ≥ 1`), `W_G ≠ ∅` and every finite query number `n`, the infimum over all `n`-query testers
(sequential strategies with outcomes in `W_G`) of `∫_{W_G} dW E[d_tr(ρ_W, ρ_Ŵ)²]` (Haar measure on
`W_G`) equals `1 - λ_max(E_n)`, and a parallel tester attains it. -/
theorem theorem_25 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {d₁ d₂ : ℕ} (U₁ : G →* UMat (Fin d₁))
    (U₂ : G →* UMat (Fin d₂)) (hU₁ : Continuous fun g => rm U₁ g)
    (hU₂ : Continuous fun g => rm U₂ g) (hd₁ : 1 ≤ d₁)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim m M : Λ → ℕ)
    (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ)
    (T₁ : Matrix (IsoIdx Λ dim m) (Fin d₁) ℂ) (T₂ : Matrix (IsoIdx Λ dim M) (Fin d₂) ℂ)
    (hT₁ : IsIsoDecomp (rm U₁) Λ dim m irr T₁) (hT₂ : IsIsoDecomp (rm U₂) Λ dim M irr T₂)
    (hW : (covIso (rm U₁) (rm U₂)).Nonempty) (n : ℕ) :
    (⨅ (r : ℕ) (S : SeqStrategy (Fin d₁) (Fin d₂) n r (Matrix (Fin d₂) (Fin d₁) ℂ))
        (_ : ∀ W ∈ covIso (rm U₁) (rm U₂), S.law (conjMap W) (covIso (rm U₁) (rm U₂))ᶜ = 0),
        ∫⁻ W, ∫⁻ V, ENNReal.ofReal (choiDistIso W V ^ 2) ∂(S.law (conjMap W))
          ∂(haarCovIso dim m M T₁ T₂)) =
      ENNReal.ofReal (1 - lamMax (estMatrix dim m M n)) ∧
    ∃ (r : ℕ) (P : ParProtocol (Fin d₁) (Fin d₂) n r (Matrix (Fin d₂) (Fin d₁) ℂ)),
      (∀ W ∈ covIso (rm U₁) (rm U₂), P.law (conjMap W) (covIso (rm U₁) (rm U₂))ᶜ = 0) ∧
      ∫⁻ W, ∫⁻ V, ENNReal.ofReal (choiDistIso W V ^ 2) ∂(P.law (conjMap W))
          ∂(haarCovIso dim m M T₁ T₂) =
        ENNReal.ofReal (1 - lamMax (estMatrix dim m M n)) := by sorry

end CovariantLearning
