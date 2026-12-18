-- Prove2me | Theorems.hex_74.hex_0b.Thm_IntersubjGPT_theorem_S_7
-- name    : IntersubjGPT.theorem_S_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:05.148855+00:00
-- url     : https://prove2.me/theorems/740bfb26-11fa-5c78-a0c4-a8a7d0cb246f
-- title:
--   Theorem S.7 — a continuous-outcome POVM is a PVM iff it is completely intersubjective
-- statement:
--   Let $H$ be a complex Hilbert space and $A$ a POVM on a measurable space $(X,\Sigma_X)$ (an effect-valued measure with values $0\le A(U)\le1$, $A(X)=1$, weakly $\sigma$-additive). Then $A$ is a PVM (every $A(U)$ is an orthogonal projection) if and only if $A$ is completely intersubjective in the sense of Definition S.1.
--
--   **Formalization Note** An EVM is a map from subsets of $X$ to effects that is an effect on every measurable set, equals $1_S$ on $X$, is $\sigma$-additive at every state, and is $0$ on non-measurable sets; this last convention only makes equality of EVMs (uniqueness of joint measurements, extreme points) refer to $\Sigma_X$.
--
--   Differences from the source:
--   - encoding: σ-additivity of a POVM at every state (density operator) → σ-additivity of Re⟨ψ, A(·)ψ⟩ for every vector ψ; reason: for increasing sums of positive operators weak, strong and σ-weak convergence agree, so the two σ-additivity conditions define the same POVMs
--   - encoding: an EVM is defined on the σ-algebra Σ_X → a map on all subsets of X, equal to 0 on non-measurable sets; reason: a convention that changes no EVM on Σ_X; it makes equality of EVMs mean equality on Σ_X
--   - encoding: every measurable space Y (coarse-grainings, measurements B) → measurable spaces Y in the same universe as X; reason: a Lean universe convention; every measurable space of the paper's examples, and the two-outcome spaces used in the proofs, are included
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Theorem S.7, p. 15

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

namespace IntersubjGPT

/-- Theorem S.7 (p. 15). On a complex Hilbert space of any dimension, a continuous-outcome POVM
on a measurable space is a PVM if and only if it is completely intersubjective (Definition
S.1). -/
theorem theorem_S_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] (A : Set X → H →L[ℂ] H)
    (hA : A ∈ EVMs (qEffects H) 1 (qEval H) X) :
    (∀ U, MeasurableSet U → IsStarProjection (A U)) ↔
      IsCompletelyIntersubjectiveEVM (qEffects H) 1 (qEval H) A := by sorry

end IntersubjGPT
