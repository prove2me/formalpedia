-- Prove2me | Theorems.hex_a1.hex_30.Thm_IntersubjGPT_proposition_S_3
-- name    : IntersubjGPT.proposition_S_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:04.549299+00:00
-- url     : https://prove2.me/theorems/a1305b86-9fe4-5d66-bfb1-7b4bb7b8e78f
-- title:
--   Proposition S.3 (corrected: nonempty state space) — coin tossing is (completely) α-intersubjective iff α ≤ max{2 max λ_x − 1, 0}
-- statement:
--   Let $S$ be a GPT system with a nonempty state space, $(\lambda_x)_{x\in X}$ a probability vector and $A=(\lambda_x1_S)_{x\in X}$ the coin-tossing measurement. For every $\alpha\in\mathbb R$,
--   $$A\text{ is }\alpha\text{-intersubjective}\iff\alpha\le\max\Big\{2\max_{x\in X}\lambda_x-1,\ 0\Big\},$$
--   and the same equivalence holds for complete $\alpha$-intersubjectivity.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - correction: any state space S → a nonempty state space S; reason: for S = ∅ every effect equals 0_S = 1_S, so A is α-intersubjective for every α and the 'only if' direction fails (e.g. α = 2, λ = (1)); the proof evaluates effects at states. Excluded cases: S = ∅ only
--   - encoding: max_{x∈X} λ_x → ⨆ x, λ x over the finite nonempty X; reason: a supremum of finitely many reals is their maximum
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition S.3, p. 11

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Proposition S.3 (p. 11; corrected: nonempty state space). For a nonempty state space, the
coin-tossing measurement `A = (λ_x 1_S)_{x ∈ X}` is α-intersubjective, and also completely
α-intersubjective, if and only if `α ≤ max{2 max_x λ_x − 1, 0}`. -/
theorem proposition_S_3 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    (hS : Sys.S.Nonempty) {X : Type*} [Fintype X] (lam : X → ℝ) (hlam0 : ∀ x, 0 ≤ lam x)
    (hlam1 : ∑ x, lam x = 1) (α : ℝ) :
    (IsAlphaIntersubjective (effects Sys.S) 1 α (coinToss Sys.S lam) ↔
        α ≤ max (2 * (⨆ x, lam x) - 1) 0) ∧
      (IsCompletelyAlphaIntersubjective (effects Sys.S) 1 α (coinToss Sys.S lam) ↔
        α ≤ max (2 * (⨆ x, lam x) - 1) 0) := by sorry

end IntersubjGPT
