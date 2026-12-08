-- Prove2me | Theorems.hex_6a.hex_ea.Thm_SteeringCondExp_proposition_14
-- name    : SteeringCondExp.proposition_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:19.164925+00:00
-- url     : https://prove2.me/theorems/6aea2b6c-fe3e-5c35-a5ac-5b4d3fb28adf
-- title:
--   Proposition 14 — mixed-state one-way steering ⇔ state-preserving conditional expectation and a factorization with a pure factor
-- statement:
--   Let $A,B$ be commuting factors on $H$ with $A\vee B=B(H)$, $\omega$ a normal state on $B(H)$ and $p=\operatorname{supp}(\omega_B)\in B$. Equivalent:
--   (a) $B$ can steer $A$ relative to $\omega$;
--   (b) there is an $\omega$-preserving normal conditional expectation $E:B'\to A$ ($\omega|_{B'}=\omega|_A\circ E$), and a tensor product decomposition $pH=H_0\otimes H_1$ with $B'p\subset B(H_0)\otimes1$ and $\omega=\omega_0\otimes\omega_1$ on $B(pH)$, $\omega_0$ pure.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: supp φ, the smallest projection p in the algebra with φ(p) = 1 → 1 − sup{q ∈ algebra projection : φ(q) = 0}, i.e. the projection onto the orthogonal complement of the span of the ranges of those q (supp); reason: equal for normal positive functionals on a von Neumann algebra
--   - encoding: A ∨ B = B(H) → A′ ∩ B′ = ℂ1 (GeneratesAll); reason: double commutant theorem: (A ∪ B)″ = B(H) iff (A ∪ B)′ = ℂ1
--   - encoding: ω a pure normal state → ω a vector state ⟨Ω, · Ω⟩ with ‖Ω‖ = 1; reason: the normal pure states of B(H) are exactly the vector states
--   - encoding: tensor product decomposition H = H₀ ⊗ H₁ (suppressing the unitary V) → a bounded bilinear τ : H₀ × H₁ → H with ⟨τ(a,b), τ(c,d)⟩ = ⟨a,c⟩⟨b,d⟩ and dense span (IsHilbertTensor); x ⊗ y is any operator T with T(τ(a,b)) = τ(xa, yb); reason: universal property of the Hilbert tensor product: τ is the unitary V; H₀, H₁ range over Hilbert spaces in Type
--   - encoding: B′p ⊂ B(H₀) ⊗ 1 and ω on B(pH) → the compression of each b′ ∈ B′ to pH is x₀ ⊗ 1; ω on B(pH) is Y ↦ ω(pYp); reason: p ∈ B commutes with B′, so b′p is the compression; pωp is the paper’s ω on B(pH)
--   - encoding: ω = ω₀ ⊗ ω₁ → ω(x₀ ⊗ y₁) = ω₀(x₀) ω₁(y₁) for all x₀ ∈ B(H₀), y₁ ∈ B(H₁); reason: a normal state is determined by its values on elementary tensors
-- source:
--   arXiv:2608.10783v1, Proposition 14, p. 16 (PDF page 16)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators
import Definitions.hex_da.hex_ae.Def_SteeringCondExp_Tensor

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Proposition 14 (arXiv:2608.10783v1, p. 16): let `A, B` be commuting factors on `H` with
`A ∨ B = B(H)`, `ω` a normal state on `B(H)` and `p = supp(ω_B) ∈ B`. Equivalent:
(a) `B` can steer `A` relative to `ω`;
(b) there is an `ω`-preserving normal conditional expectation `E : B′ → A`, and a tensor product
    decomposition `pH = H₀ ⊗ H₁` with `B′p ⊂ B(H₀) ⊗ 1` and `ω = ω₀ ⊗ ω₁` on `B(pH)`, `ω₀` pure. -/
theorem proposition_14 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (hgen : GeneratesAll A B) (ω : (H →L[ℂ] H) → ℂ) (hω : IsNormalStateOn Set.univ 1 ω) :
    CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 ω ↔
      ((∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp B.commutant A E ∧
          ∀ b ∈ B.commutant, ω (E b) = ω b) ∧
        ∃ (H₀ : Type) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀) (_ : CompleteSpace H₀)
          (H₁ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁) (_ : CompleteSpace H₁)
          (τ : H₀ →L[ℂ] H₁ →L[ℂ] suppSubspace (B : Set (H →L[ℂ] H)) ω), IsHilbertTensor τ ∧
          (∀ b ∈ B.commutant, ∃ x₀ : H₀ →L[ℂ] H₀,
            IsTensorOp τ x₀ 1 (compress (suppSubspace (B : Set (H →L[ℂ] H)) ω) b)) ∧
          ∃ Ω₀ : H₀, ‖Ω₀‖ = 1 ∧ ∃ ω₁ : (H₁ →L[ℂ] H₁) → ℂ, IsNormalStateOn Set.univ 1 ω₁ ∧
            ∀ (x₀ : H₀ →L[ℂ] H₀) (y₁ : H₁ →L[ℂ] H₁)
              (T : suppSubspace (B : Set (H →L[ℂ] H)) ω →L[ℂ] suppSubspace (B : Set (H →L[ℂ] H)) ω),
              IsTensorOp τ x₀ y₁ T →
                ω (lift (suppSubspace (B : Set (H →L[ℂ] H)) ω) T) = vecState Ω₀ x₀ * ω₁ y₁) := by sorry

end SteeringCondExp
