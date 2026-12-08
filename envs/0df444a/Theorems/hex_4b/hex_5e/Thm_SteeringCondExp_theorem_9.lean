-- Prove2me | Theorems.hex_4b.hex_5e.Thm_SteeringCondExp_theorem_9
-- name    : SteeringCondExp.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:25.028414+00:00
-- url     : https://prove2.me/theorems/4b5e2fcb-f77f-559f-904a-1518691979e9
-- title:
--   Theorem 9 — one-way steering relative to a state vector ⇔ ensemble extension ⇔ an $\Omega$-preserving conditional expectation $B'\to A$
-- statement:
--   Let $A,B\subset B(H)$ be commuting factors on a separable Hilbert space and $\Omega\in H$ a state vector. Equivalent:
--   (a) $B$ can steer $A$ relative to $\Omega$;
--   (b) every ensemble on $A$ with average state $\omega_A$ extends to an ensemble on $B'$ with average state $\omega_{B'}$;
--   (c) there is an $\Omega$-preserving normal conditional expectation $E:B'\to A$, i.e. $\omega_{B'}=\omega_A\circ E$.
--   Moreover the equivalent conditions imply that every normal state $\psi_A$ on $A$ with $\operatorname{supp}\psi_A\lesssim\operatorname{supp}\omega_A$ (Murray–von Neumann order in $A$) has a purification $\Psi\in H$ ($\langle\Psi,a\Psi\rangle=\psi_A(a)$ for $a\in A$) relative to which $B$ can steer $A$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: supp φ, the smallest projection p in the algebra with φ(p) = 1 → 1 − sup{q ∈ algebra projection : φ(q) = 0}, i.e. the projection onto the orthogonal complement of the span of the ranges of those q (supp); reason: equal for normal positive functionals on a von Neumann algebra
-- source:
--   arXiv:2608.10783v1, Theorem 9, p. 14 (PDF page 14)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Theorem 9 (arXiv:2608.10783v1, p. 14; = Theorem B): let `A, B ⊂ B(H)` be commuting factors and
`Ω ∈ H` a state vector. Equivalent:
(a) `B` can steer `A` relative to `Ω`;
(b) every ensemble on `A` with average state `ω_A` extends to an ensemble on `B′` with average
    state `ω_{B′}`;
(c) there is an `Ω`-preserving normal conditional expectation `E : B′ → A`, `ω_{B′} = ω_A ∘ E`.
The equivalent conditions imply that every normal state `ψ_A` on `A` with
`supp ψ_A ≲ supp ω_A` has a purification `Ψ ∈ H` relative to which `B` can steer `A`. -/
theorem theorem_9 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (Ω : H) (hΩ : ‖Ω‖ = 1) :
    List.TFAE
      [CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ω),
       ∀ (ι : Type) [Countable ι] (ωA : ι → (H →L[ℂ] H) → ℂ),
         IsEnsembleOn (A : Set (H →L[ℂ] H)) ωA (vecState Ω) →
         ∃ ωB : ι → (H →L[ℂ] H) → ℂ,
           IsEnsembleOn (B.commutant : Set (H →L[ℂ] H)) ωB (vecState Ω) ∧
             ∀ x, ∀ a ∈ A, ωB x a = ωA x a,
       ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp B.commutant A E ∧
         ∀ b ∈ B.commutant, vecState Ω (E b) = vecState Ω b] ∧
    (CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ω) →
      ∀ ψ : (H →L[ℂ] H) → ℂ, IsNormalStateOn (A : Set (H →L[ℂ] H)) 1 ψ →
        MvNLe (A : Set (H →L[ℂ] H)) (supp (A : Set (H →L[ℂ] H)) ψ)
          (supp (A : Set (H →L[ℂ] H)) (vecState Ω)) →
        ∃ Ψ : H, ‖Ψ‖ = 1 ∧ (∀ a ∈ A, vecState Ψ a = ψ a) ∧
          CanSteer (B : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ψ)) := by sorry

end SteeringCondExp
