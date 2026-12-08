-- Prove2me | Theorems.hex_8c.hex_c4.Thm_SteeringCondExp_lemma_2
-- name    : SteeringCondExp.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:28.81421+00:00
-- url     : https://prove2.me/theorems/8cc465d2-f65d-57af-a728-0330a9c57c5b
-- title:
--   Lemma 2 — functorial properties of the Petz dual
-- statement:
--   Let $(L,\chi)$, $(N,\varphi)$, $(M,\omega)$ be JBW\*-algebras with faithful normal states.
--   1. If $M,N$ are von Neumann algebras, $\alpha:(N,\varphi)\to(M,\omega)$ is state-preserving normal unital positive and $\beta$ its Petz dual, then $\alpha$ is completely positive iff $\beta$ is.
--   2. The Petz dual of $\beta$ is $\alpha$.
--   3. If $\beta_1,\beta_2$ are the Petz duals of $\alpha_1:(N,\varphi)\to(L,\chi)$, $\alpha_2:(L,\chi)\to(M,\omega)$, then the Petz dual of $\alpha_2\circ\alpha_1$ is $\beta_1\circ\beta_2$.
--   4. The Petz dual of a state-preserving J\*-isomorphism $\alpha$ is $\alpha^{-1}$.
--   5. If $N\subset M$ and $E:M\to N$ is a conditional expectation with $\omega=\varphi\circ E$, the Petz dual of $E$ is the embedding $\iota:N\hookrightarrow M$.
--
--   Differences from the source:
--   - encoding: JBW*-algebra with separable predual [58] → JBWStarAlgebra: complex Banach Jordan *-algebra with unit, JB*-norm axioms and a closed separable subspace of the dual whose evaluation map is a bijective isometry onto the dual of that subspace; reason: a JBW*-algebra is a JB*-algebra that is a dual Banach space; its predual is unique
--   - encoding: normal (ultraweakly continuous) map between JBW*-algebras → f ∘ α ∈ N_* for every f ∈ M_* (IsNormalMap); reason: a bounded map is weak*-continuous iff its adjoint preserves the preduals; positive unital maps are bounded
--   - encoding: Petz dual β = Γ_ϕ⁻¹ ∘ α_* ∘ Γ_ω (18) built from the self-polar forms s_ω, s_ϕ [63, 64] → IsPetzDual α β ϕ ω: there are self-polar forms s_ω, s_ϕ with Γ(1) = ω, ϕ such that s_ω(x, α y) = s_ϕ(β x, y) (20); reason: existence and uniqueness of self-polar forms are quoted by the paper [63, 64]; with them (20) characterizes the Petz dual
--   - encoding: M, N von Neumann algebras (as JBW*-algebras with a ∘ b = ½(ab + ba)) → types carrying a C*-algebra structure and a JBW*-structure on the same Banach *-space with jmul a b = ½(ab + ba) (IsWStar); reason: a C*-algebra with a predual is a W*-algebra, i.e. (Sakai) a von Neumann algebra
--   - encoding: N ⊂ M a JBW*-subalgebra (item 5) → a second JBW*-algebra N with an injective normal unital J*-homomorphism ι : N → M, and E : M → N normal unital positive with E ∘ ι = id; reason: a JBW*-subalgebra is a JBW*-algebra and its inclusion is such a ι; conversely the range of ι is a JBW*-subalgebra
-- source:
--   arXiv:2608.10783v1, Lemma 2, p. 10 (PDF page 10)

import Mathlib
import Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar

open SteeringCondExp.JBWStarAlgebra
open scoped ComplexOrder

universe u v w

namespace SteeringCondExp

/-- Lemma 2 (arXiv:2608.10783v1, p. 10): functorial properties of the Petz dual, for pairs
`(L, χ)`, `(N, ϕ)`, `(M, ω)` of JBW*-algebras with faithful normal states.
1. (`M, N` von Neumann algebras) for a state-preserving normal unital positive `α : (N, ϕ) → (M, ω)`
   with Petz dual `β`: `α` is completely positive iff `β` is;
2. the Petz dual of `β` is `α`;
3. if `β₁, β₂` are the Petz duals of `α₁ : (N, ϕ) → (L, χ)`, `α₂ : (L, χ) → (M, ω)`, then the
   Petz dual of `α₂ ∘ α₁` is `β₁ ∘ β₂`;
4. the Petz dual of a state-preserving J*-isomorphism `α` is `α⁻¹`;
5. if `N ⊂ M` (embedding `ι`, an injective normal unital J*-homomorphism) and `E : M → N` is a
   conditional expectation with `ω = ϕ ∘ E`, then the Petz dual of `E` is `ι`. -/
theorem lemma_2 :
    -- item 1
    (∀ {N : Type u} {M : Type v} [CStarAlgebra N] [JBWStarAlgebra N] [CStarAlgebra M]
      [JBWStarAlgebra M], IsWStar N → IsWStar M →
      ∀ (ϕ : N → ℂ) (ω : M → ℂ), IsNormalState ϕ → IsNormalState ω → IsFaithfulFun ϕ →
        IsFaithfulFun ω → ∀ (α : N →ₗ[ℂ] M), IsNUP α → IsStatePreserving α ϕ ω →
        ∀ (β : M →ₗ[ℂ] N), IsPetzDual α β ϕ ω → (IsCP α ↔ IsCP β)) ∧
    -- items 2-5
    (∀ {L : Type u} {N : Type v} {M : Type w}
      [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
      [StarAddMonoid L] [StarModule ℂ L] [JBWStarAlgebra L]
      [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
      [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
      [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
      [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]
      (χ : L → ℂ) (ϕ : N → ℂ) (ω : M → ℂ),
      IsNormalState χ → IsNormalState ϕ → IsNormalState ω →
      IsFaithfulFun χ → IsFaithfulFun ϕ → IsFaithfulFun ω →
      -- item 2
      (∀ (α : N →ₗ[ℂ] M) (β : M →ₗ[ℂ] N), IsNUP α → IsStatePreserving α ϕ ω →
        IsPetzDual α β ϕ ω → IsPetzDual β α ω ϕ) ∧
      -- item 3
      (∀ (α₁ : N →ₗ[ℂ] L) (α₂ : L →ₗ[ℂ] M) (β₁ : L →ₗ[ℂ] N) (β₂ : M →ₗ[ℂ] L),
        IsNUP α₁ → IsStatePreserving α₁ ϕ χ → IsNUP α₂ → IsStatePreserving α₂ χ ω →
        IsPetzDual α₁ β₁ ϕ χ → IsPetzDual α₂ β₂ χ ω →
        IsPetzDual (α₂ ∘ₗ α₁) (β₁ ∘ₗ β₂) ϕ ω) ∧
      -- item 4
      (∀ (α : N ≃ₗ[ℂ] M), IsJStarHom (α : N →ₗ[ℂ] M) → IsStatePreserving (α : N →ₗ[ℂ] M) ϕ ω →
        IsPetzDual (α : N →ₗ[ℂ] M) (α.symm : M →ₗ[ℂ] N) ϕ ω) ∧
      -- item 5
      (∀ (ι : N →ₗ[ℂ] M) (E : M →ₗ[ℂ] N), Function.Injective ι → IsJStarHom ι → IsNUP ι →
        IsNUP E → (∀ y, E (ι y) = y) → IsStatePreserving E ω ϕ →
        IsPetzDual E ι ω ϕ)) := by sorry

end SteeringCondExp
