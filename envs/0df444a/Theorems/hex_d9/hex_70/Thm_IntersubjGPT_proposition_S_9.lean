-- Prove2me | Theorems.hex_d9.hex_70.Thm_IntersubjGPT_proposition_S_9
-- name    : IntersubjGPT.proposition_S_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:11.795498+00:00
-- url     : https://prove2.me/theorems/d97030f8-f520-5795-8eaf-6c2a5371284b
-- title:
--   Proposition S.9 — if λA + (1−λ)B is (completely) intersubjective, so is A
-- statement:
--   Let $S$ be a GPT system, $A,B\in M_S(X)$ EVMs, $\lambda\in(0,1]$ and $C=\lambda A+(1-\lambda)B$. If $C$ is intersubjective then $A$ is intersubjective, and if $C$ is completely intersubjective then $A$ is completely intersubjective.
--
--   **Formalization Note** An EVM is a map from subsets of $X$ to effects that is an effect on every measurable set, equals $1_S$ on $X$, is $\sigma$-additive at every state, and is $0$ on non-measurable sets; this last convention only makes equality of EVMs (uniqueness of joint measurements, extreme points) refer to $\Sigma_X$.
--
--   Differences from the source:
--   - encoding: an EVM is defined on the σ-algebra Σ_X → a map on all subsets of X, equal to 0 on non-measurable sets; reason: a convention that changes no EVM on Σ_X; it makes equality of EVMs mean equality on Σ_X
--   - encoding: every measurable space Y (coarse-grainings, measurements B) → measurable spaces Y in the same universe as X; reason: a Lean universe convention; every measurable space of the paper's examples, and the two-outcome spaces used in the proofs, are included
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition S.9, p. 15

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

namespace IntersubjGPT

/-- Proposition S.9 (p. 15). For EVMs `A, B` on `X` and `λ ∈ (0, 1]`: if `C = λA + (1 − λ)B` is
(completely) intersubjective, then `A` is (completely) intersubjective. -/
theorem proposition_S_9 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [MeasurableSpace X] (A B : Set X → Sys.S → ℝ)
    (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) (hB : B ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) (mixture t A B) → IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A) ∧
      (IsCompletelyIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) (mixture t A B) →
        IsCompletelyIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A) := by sorry

end IntersubjGPT
