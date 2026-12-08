-- Prove2me | Theorems.hex_49.hex_eb.Thm_SteeringCondExp_lemma_1
-- name    : SteeringCondExp.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:24.149083+00:00
-- url     : https://prove2.me/theorems/49eba07e-18f6-5b3c-8946-9c082f6dcd7a
-- title:
--   Lemma 1 — Jordan–Schwarz inequality and the multiplicative domain of a normal unital positive map
-- statement:
--   Let $\alpha:N\to M$ be a normal unital positive map between JBW\*-algebras. Then
--   $$\alpha(a)\circ\alpha(a^*)\le\alpha(a\circ a^*),\qquad a\in N. \tag{10}$$
--   With $\mathrm{MD}(\alpha)$ the set of $a\in N$ for which (10) is an equality:
--   1. $a\in\mathrm{MD}(\alpha)$ iff $\alpha(a\circ b)=\alpha(a)\circ\alpha(b)$ for all $b\in N$;
--   2. $\mathrm{MD}(\alpha)$ is a JBW\*-subalgebra of $N$ (a unital, $*$-closed, Jordan-closed, ultraweakly closed subspace).
--
--   Differences from the source:
--   - encoding: JBW*-algebra with separable predual [58] → JBWStarAlgebra: complex Banach Jordan *-algebra with unit, JB*-norm axioms and a closed separable subspace of the dual whose evaluation map is a bijective isometry onto the dual of that subspace; reason: a JBW*-algebra is a JB*-algebra that is a dual Banach space; its predual is unique
--   - encoding: normal (ultraweakly continuous) map between JBW*-algebras → f ∘ α ∈ N_* for every f ∈ M_* (IsNormalMap); reason: a bounded map is weak*-continuous iff its adjoint preserves the preduals; positive unital maps are bounded
-- source:
--   arXiv:2608.10783v1, Lemma 1, p. 8 (PDF page 8)

import Mathlib
import Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar

open SteeringCondExp.JBWStarAlgebra
open scoped ComplexOrder

namespace SteeringCondExp

/-- Lemma 1 (arXiv:2608.10783v1, p. 8): let `α : N → M` be a normal unital positive map between
JBW*-algebras. Then the Jordan–Schwarz inequality (10) `α(a) ∘ α(a^*) ≤ α(a ∘ a^*)` holds for all
`a ∈ N`; and, with `MD(α)` the set of `a` for which (10) is an equality,
1. `a ∈ MD(α)` iff `α(a ∘ b) = α(a) ∘ α(b)` for all `b ∈ N`;
2. `MD(α)` is a JBW*-subalgebra of `N`. -/
theorem lemma_1 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]
    (α : N →ₗ[ℂ] M) (hα : IsNUP α) :
    (∀ a : N, JLe (jmul (α a) (α (star a))) (α (jmul a (star a)))) ∧
    (∀ a : N, a ∈ MD α ↔ ∀ b : N, α (jmul a b) = jmul (α a) (α b)) ∧
    IsJBWSubalgebra (MD α) (jone : N) := by sorry

end SteeringCondExp
