-- Prove2me | Theorems.hex_61.hex_9b.Thm_SubmodGAPRandOrder_lemma_3_5
-- name    : SubmodGAPRandOrder.lemma_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:12.241697+00:00
-- url     : https://prove2.me/theorems/619b049a-0355-5573-b7c2-c80eac544b8c
-- title:
--   Lemma 3.5 — InfeasibleSubGAP earns E[f(x)] ≥ β(2/√e − 1 − o(1)) f(x*)
-- statement:
--   Let $x$ be the (possibly infeasible) assignment computed by Algorithm 1 (sampling length $\lfloor n/\sqrt e\rfloor$) with a fractional $\beta$-approximate subroutine. Then
--   $$\mathbb E[f(x)]\ge\beta\Big(\frac2{\sqrt e}-1-o(1)\Big)f(x^*),$$
--   where the $o(1)$ depends only on the number $n$ of items.
--
--   Differences from the source:
--   - encoding: assignments x ∈ {0,1}^{n×m}, items [n], agents [m] → sets of pairs Finset (Fin n × Fin m); items Fin n, agents Fin m; round ℓ is the 0-based index ℓ − 1 of π; reason: Lean convention; same instances
--   - reading: costs c_{i,j} (sign not stated) → 0 ≤ c_{i,j} in every instance (with B_j > 0 and c_{i,j} ≤ B_j); reason: the paper calls them costs and applies Markov's inequality to sums of them (proof of Lemma 3.3, p. 9); excluded case: negative costs
--   - reading: β, "the approximation" (range not stated) → 0 ≤ β ≤ 1; reason: β is the approximation ratio of a maximization subroutine; α = β(…) must lie in [0, 1] (p. 7)
--   - generalization: F(x̃(Q_ℓ)) ≥ β f(x*(Q_ℓ)) for the computed x̃ (p. 7) → E_x̃[F(x̃(Q))] ≥ β f(x*(Q)) over the subroutine's randomness, for every Q; reason: the proofs use only the expectation (pp. 9–11); the pointwise guarantee implies it, so the paper's subroutines are covered
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - encoding: o(1), a term vanishing as n → ∞ → a function ε : ℕ → ℝ with ε(n) → 0, chosen before the number of agents, the instance, the subroutine and β; reason: the paper's o(1) depends on n only (p. 7)
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 3.5, p. 11

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
open Filter Topology

namespace SubmodGAPRandOrder

/-- **Lemma 3.5** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 3.5, p. 11). Let `x` be the (possibly infeasible) assignment
computed by Algorithm 1 (sampling length `t = ⌊n/√e⌋`). Then
`E[f(x)] ≥ β (2/√e − 1 − o(1)) f(x*)`.

**Formalization Note.** The `o(1)` is a function `ε(n) → 0` of the number of items only, chosen
before the instance: it does not depend on `m`, `f`, `c`, `B`, the subroutine or `β`. Expectation
over `gapRunDist I sub ⌊n/√e⌋`. The subroutine
`sub` is a fractional `β`-approximate assignment subroutine (`IsApproxSubroutine`: local, feasible
for (2) on the revealed set, `E[F(x̃(Q))] ≥ β f(x*(Q))`), `0 ≤ β ≤ 1`. -/
theorem lemma_3_5 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (I : Instance n m) (sub : Subroutine n m) (β : ℝ), 0 ≤ β → β ≤ 1 →
        IsApproxSubroutine sub β →
        β * (2 / Real.sqrt (Real.exp 1) - 1 - ε n) * I.opt ≤
          expect (gapRunDist I sub (gapThreshold n))
            (fun r => I.f (alg1Out I (gapThreshold n) r)) := by sorry

end SubmodGAPRandOrder
