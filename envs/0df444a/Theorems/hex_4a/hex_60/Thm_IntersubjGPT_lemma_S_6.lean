-- Prove2me | Theorems.hex_4a.hex_60.Thm_IntersubjGPT_lemma_S_6
-- name    : IntersubjGPT.lemma_S_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:08.419573+00:00
-- url     : https://prove2.me/theorems/4a606425-2704-5686-a0a4-4707209deb13
-- title:
--   Lemma S.6 — an EVM is completely intersubjective iff every A(U) is a sharp effect
-- statement:
--   Let $S$ be a GPT system, $(X,\Sigma_X)$ a measurable space and $A\in M_S(X)$ an EVM. Then $A$ is completely intersubjective (Definition S.1) if and only if $A(U)$ is a sharp effect for every $U\in\Sigma_X$.
--
--   **Formalization Note** An EVM is a map from subsets of $X$ to effects that is an effect on every measurable set, equals $1_S$ on $X$, is $\sigma$-additive at every state, and is $0$ on non-measurable sets; this last convention only makes equality of EVMs (uniqueness of joint measurements, extreme points) refer to $\Sigma_X$.
--
--   Differences from the source:
--   - encoding: an EVM is defined on the σ-algebra Σ_X → a map on all subsets of X, equal to 0 on non-measurable sets; reason: a convention that changes no EVM on Σ_X; it makes equality of EVMs mean equality on Σ_X
--   - encoding: every measurable space Y (coarse-grainings, measurements B) → measurable spaces Y in the same universe as X; reason: a Lean universe convention; every measurable space of the paper's examples, and the two-outcome spaces used in the proofs, are included
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Lemma S.6, p. 14

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

namespace IntersubjGPT

/-- Lemma S.6 (p. 14). An EVM `A` on a measurable space `X` is completely intersubjective
(Definition S.1) if and only if `A(U)` is a sharp effect for every measurable `U`. -/
theorem lemma_S_6 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [MeasurableSpace X] (A : Set X → Sys.S → ℝ)
    (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) :
    IsCompletelyIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A ↔
      ∀ U, MeasurableSet U → IsSharpEffect (effects Sys.S) 1 (A U) := by sorry

end IntersubjGPT
