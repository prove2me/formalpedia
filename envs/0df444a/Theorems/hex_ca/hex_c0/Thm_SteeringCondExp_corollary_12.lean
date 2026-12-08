-- Prove2me | Theorems.hex_ca.hex_c0.Thm_SteeringCondExp_corollary_12
-- name    : SteeringCondExp.corollary_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:14.804717+00:00
-- url     : https://prove2.me/theorems/cac0ca67-65c4-5ad6-a9b4-c064f69ad482
-- title:
--   Corollary 12 — lifting below $\varphi$ ⇔ an $\omega$-preserving normal conditional expectation $M\to N$
-- statement:
--   Let $N\subset M$ be von Neumann algebras, $\omega$ a normal state on $M$, $\varphi=\omega|_N$, and suppose $\varphi$ has central support $1$. Equivalent: (a) for every $\varphi_1\in N_*$ with $0\le\varphi_1\le\varphi$ there is $\omega_1\in M_*$ with $0\le\omega_1\le\omega$ and $\omega_1|_N=\varphi_1$; (b) there is an $\omega$-preserving normal conditional expectation $E:M\to N$, i.e. $\omega=\varphi\circ E$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: supp φ, the smallest projection p in the algebra with φ(p) = 1 → 1 − sup{q ∈ algebra projection : φ(q) = 0}, i.e. the projection onto the orthogonal complement of the span of the ranges of those q (supp); reason: equal for normal positive functionals on a von Neumann algebra
-- source:
--   arXiv:2608.10783v1, Corollary 12, p. 15 (PDF page 15)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Corollary 12 (arXiv:2608.10783v1, p. 15): let `N ⊂ M` be von Neumann algebras, `ω` a normal
state on `M` and `ϕ = ω|_N`, and suppose `ϕ` has central support `1` (the central cover of
`supp ϕ` in `N` is `1`). Equivalent: (a) every `ϕ₁ ∈ N_*` with `0 ≤ ϕ₁ ≤ ϕ` is `ω₁|_N` for some
`ω₁ ∈ M_*` with `0 ≤ ω₁ ≤ ω`; (b) there is an `ω`-preserving normal conditional expectation
`E : M → N`, `ω = ϕ ∘ E`. -/
theorem corollary_12 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N M : VonNeumannAlgebra H) (hNM : N ≤ M) (ω : (H →L[ℂ] H) → ℂ)
    (hω : IsNormalStateOn (M : Set (H →L[ℂ] H)) 1 ω)
    (hcs : IsCentralCover (N : Set (H →L[ℂ] H)) (supp (N : Set (H →L[ℂ] H)) ω) 1) :
    (∀ ϕ₁ : (H →L[ℂ] H) → ℂ, IsNormalPosOn (N : Set (H →L[ℂ] H)) ϕ₁ →
        FunLEOn (N : Set (H →L[ℂ] H)) ϕ₁ ω →
        ∃ ω₁ : (H →L[ℂ] H) → ℂ, IsNormalPosOn (M : Set (H →L[ℂ] H)) ω₁ ∧
          FunLEOn (M : Set (H →L[ℂ] H)) ω₁ ω ∧ ∀ x ∈ N, ω₁ x = ϕ₁ x) ↔
      ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp M N E ∧ ∀ x ∈ M, ω (E x) = ω x := by sorry

end SteeringCondExp
