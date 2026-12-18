-- Prove2me | Theorems.hex_b4.hex_80.Thm_IntersubjGPT_proposition_S_11
-- name    : IntersubjGPT.proposition_S_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:15.448461+00:00
-- url     : https://prove2.me/theorems/b480edb2-48eb-58b5-b01b-0ab076cd771c
-- title:
--   Proposition S.11 — every extreme EVM is intersubjective
-- statement:
--   Let $S$ be a GPT system. Every extreme point of the convex set $M_S(X)$ of EVMs on a measurable space $X$ is intersubjective (Definition S.1).
--
--   **Formalization Note** An EVM is a map from subsets of $X$ to effects that is an effect on every measurable set, equals $1_S$ on $X$, is $\sigma$-additive at every state, and is $0$ on non-measurable sets; this last convention only makes equality of EVMs (uniqueness of joint measurements, extreme points) refer to $\Sigma_X$.
--
--   Differences from the source:
--   - encoding: an EVM is defined on the σ-algebra Σ_X → a map on all subsets of X, equal to 0 on non-measurable sets; reason: a convention that changes no EVM on Σ_X; it makes equality of EVMs mean equality on Σ_X
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition S.11, p. 16

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

namespace IntersubjGPT

/-- Proposition S.11 (p. 16). Every extreme point of the set `M_S(X)` of EVMs is an
intersubjective measurement (Definition S.1). -/
theorem proposition_S_11 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [MeasurableSpace X] (A : Set X → Sys.S → ℝ)
    (hA : A ∈ Set.extremePoints ℝ (EVMs (effects Sys.S) 1 (gptEval Sys.S) X)) :
    IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A := by sorry

end IntersubjGPT
