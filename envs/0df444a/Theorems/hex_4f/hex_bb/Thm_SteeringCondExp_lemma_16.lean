-- Prove2me | Theorems.hex_4f.hex_bb.Thm_SteeringCondExp_lemma_16
-- name    : SteeringCondExp.lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:53.789477+00:00
-- url     : https://prove2.me/theorems/4fbbc68a-e37a-5cd0-b88a-6ab0f04f6257
-- title:
--   Lemma 16 — uncorrelated purification ⇔ tensor factorization with a pure factor
-- statement:
--   Let $M$ be a factor on $H$ and $\omega$ a normal state on $B(H)$ whose marginal on $M$ is faithful. Equivalent:
--   (a) some purification $\Omega\in H\otimes K$ of $\omega$ ($K$ a separable Hilbert space) is uncorrelated between $M'$ and $K$: $\langle\Omega,(a\otimes1)\Omega\rangle=\omega(a)$ and $\langle\Omega,(b\otimes c)\Omega\rangle=\omega(b)\langle\Omega,(1\otimes c)\Omega\rangle$ for $b\in M'$, $c\in B(K)$ (39);
--   (b) there is a tensor product decomposition $H=H_0\otimes H_1$ with $M'\subset B(H_0)\otimes1$ and $\omega=\omega_0\otimes\omega_1$, $\omega_0$ a pure state on $B(H_0)$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: ω a pure normal state → ω a vector state ⟨Ω, · Ω⟩ with ‖Ω‖ = 1; reason: the normal pure states of B(H) are exactly the vector states
--   - encoding: tensor product decomposition H = H₀ ⊗ H₁ (suppressing the unitary V) → a bounded bilinear τ : H₀ × H₁ → H with ⟨τ(a,b), τ(c,d)⟩ = ⟨a,c⟩⟨b,d⟩ and dense span (IsHilbertTensor); x ⊗ y is any operator T with T(τ(a,b)) = τ(xa, yb); reason: universal property of the Hilbert tensor product: τ is the unitary V; H₀, H₁ range over Hilbert spaces in Type
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
--   - reading: (39) "for a ∈ M, b ∈ M′, c ∈ B(K)": ⟨Ω, (a ⊗ 1)Ω⟩ = ω(a) → ⟨Ω, (a ⊗ 1)Ω⟩ = ω(a) for every a ∈ B(H); reason: "a purification of ω" fixes the reduced state of Ω on all of B(H), and the proof (b ⇒ a) constructs Ω purifying ω on B(H)
--   - encoding: ω = ω₀ ⊗ ω₁ → ω(x₀ ⊗ y₁) = ω₀(x₀) ω₁(y₁) for all x₀ ∈ B(H₀), y₁ ∈ B(H₁); reason: a normal state is determined by its values on elementary tensors
-- source:
--   arXiv:2608.10783v1, Lemma 16, p. 17 (PDF page 17)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators
import Definitions.hex_da.hex_ae.Def_SteeringCondExp_Tensor

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 16 (arXiv:2608.10783v1, p. 17): let `M` be a factor on `H` and `ω` a normal state on
`B(H)` whose marginal on `M` is faithful. Equivalent:
(a) some purification `Ω ∈ H ⊗ K` of `ω` is uncorrelated between `M′` and the purifying system
    `K`: `⟨Ω, (a ⊗ 1)Ω⟩ = ω(a)` and `⟨Ω, (b ⊗ c)Ω⟩ = ω(b)⟨Ω, (1 ⊗ c)Ω⟩` for `b ∈ M′`, `c ∈ B(K)` (39);
(b) there is a tensor product decomposition `H = H₀ ⊗ H₁` with `M′ ⊂ B(H₀) ⊗ 1` and
    `ω = ω₀ ⊗ ω₁` with `ω₀` a pure state on `B(H₀)`. -/
theorem lemma_16 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (hM : IsFactor M) (ω : (H →L[ℂ] H) → ℂ)
    (hω : IsNormalStateOn Set.univ 1 ω) (hωM : ∀ x ∈ M, 0 ≤ x → ω x = 0 → x = 0) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (_ : TopologicalSpace.SeparableSpace K)
        (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
        (τ : H →L[ℂ] K →L[ℂ] L), IsHilbertTensor τ ∧
        ∃ Ω : L, (∀ (a : H →L[ℂ] H) (T : L →L[ℂ] L), IsTensorOp τ a 1 T → vecState Ω T = ω a) ∧
          ∀ b ∈ M.commutant, ∀ (c : K →L[ℂ] K) (T T' : L →L[ℂ] L),
            IsTensorOp τ b c T → IsTensorOp τ 1 c T' → vecState Ω T = ω b * vecState Ω T') ↔
    (∃ (H₀ : Type) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀) (_ : CompleteSpace H₀)
        (H₁ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁) (_ : CompleteSpace H₁)
        (τ : H₀ →L[ℂ] H₁ →L[ℂ] H), IsHilbertTensor τ ∧
        (∀ b ∈ M.commutant, ∃ x₀ : H₀ →L[ℂ] H₀, IsTensorOp τ x₀ 1 b) ∧
        ∃ Ω₀ : H₀, ‖Ω₀‖ = 1 ∧ ∃ ω₁ : (H₁ →L[ℂ] H₁) → ℂ, IsNormalStateOn Set.univ 1 ω₁ ∧
          ∀ (x₀ : H₀ →L[ℂ] H₀) (y₁ : H₁ →L[ℂ] H₁) (T : H →L[ℂ] H),
            IsTensorOp τ x₀ y₁ T → ω T = vecState Ω₀ x₀ * ω₁ y₁) := by sorry

end SteeringCondExp
