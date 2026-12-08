-- Prove2me | Theorems.hex_5b.hex_13.Thm_CovariantLearning_theorem_13
-- name    : CovariantLearning.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:59:38.368691+00:00
-- url     : https://prove2.me/theorems/5b13b25b-52eb-5673-8992-d2e734afa4cf
-- title:
--   Theorem 13 — lower bound n = Ω_κ(D_G/ε^{κ/2}) for learning G-covariant channels in diamond distance
-- statement:
--   **Theorem 13** (lower bound for learning covariant channels in diamond distance), arXiv:2609.39280v1, p. 41. For every `κ ∈ (0, 1)` there are `ε₀(κ) > 0` and `c(κ) > 0` such that for every compact `G` and continuous unitary representations `U₁` on `I`, `U₂` on `O` with `D_G = Σ_λ m_λ M_λ > 1`, `D″_G = Σ_λ m_λ(M_λ - m_λ) > 0` and `D″_G ≥ κ D_G` (`m_λ` multiplicities of `U₁`, `M_λ` of `U₁ ⊗ Ū₂ ⊗ U₂`), every `0 < ε ≤ ε₀(κ)`, and every `n`-query learner (adaptive `n`-slot comb followed by a measurement, estimates channels) with `Prob[d_⋄(Λ, Λ̂) ≤ ε] ≥ 2/3` for all `Λ ∈ CovChan_G(I, O)`: `n ≥ c(κ) D_G / ε^{κ/2}`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - reading: a quantum circuit using n queries → an n-slot quantum comb with memory ℂ^r (r arbitrary) followed by a measurement, estimates reported by Choi operators and required to be channels; reason: the most general adaptive strategy; the paper's proof (Lemma 29) works with n-slot combs
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
-- source:
--   arXiv:2609.39280v1, Theorem 13, p. 41

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 13** (lower bound for learning covariant channels in diamond distance),
arXiv:2609.39280v1, p. 41. For every `κ ∈ (0, 1)` there are `ε₀(κ) > 0` and `c(κ) > 0` such that for
every compact `G` and continuous unitary representations `U₁` on `I`, `U₂` on `O` with
`D_G = Σ_λ m_λ M_λ > 1`, `D″_G = Σ_λ m_λ(M_λ - m_λ) > 0` and `D″_G ≥ κ D_G` (`m_λ` multiplicities of
`U₁`, `M_λ` of `U₁ ⊗ Ū₂ ⊗ U₂`), every `0 < ε ≤ ε₀(κ)`, and every `n`-query learner (adaptive
`n`-slot comb followed by a measurement, estimates channels) with
`Prob[d_⋄(Λ, Λ̂) ≤ ε] ≥ 2/3` for all `Λ ∈ CovChan_G(I, O)`: `n ≥ c(κ) D_G / ε^{κ/2}`. -/
theorem theorem_13 (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      {ι κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ'] [DecidableEq κ']
      (U₁ : G →* UMat ι) (U₂ : G →* UMat κ'),
      Continuous (fun g => rm U₁ g) → Continuous (fun g => rm U₂ g) →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim m M : Λ → ℕ)
        (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ)
        (T₁ : Matrix (IsoIdx Λ dim m) ι ℂ) (T₂ : Matrix (IsoIdx Λ dim M) ((ι × κ') × κ') ℂ),
      IsIsoDecomp (rm U₁) Λ dim m irr T₁ → IsIsoDecomp (dilRep (rm U₁) (rm U₂)) Λ dim M irr T₂ →
      1 < parD m M → 0 < parD'' m M → κ * parD m M ≤ parD'' m M →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (n r : ℕ) (S : SeqStrategy ι κ' n r (Matrix (ι × κ') (ι × κ') ℂ)),
        (∀ Λc ∈ covChan (rm U₁) (rm U₂), S.law Λc {J | ¬ IsChoiOfChannel J} = 0) →
        (∀ Λc ∈ covChan (rm U₁) (rm U₂),
          ENNReal.ofReal (2 / 3) ≤ S.law Λc {J | dDiamond Λc (choiToMap J) ≤ ε}) →
        c * parD m M / ε ^ (κ / 2) ≤ n := by sorry

end CovariantLearning
