-- Prove2me | Theorems.hex_7c.hex_dc.Thm_SubmodGAPRandOrder_theorem_3_1
-- name    : SubmodGAPRandOrder.theorem_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:15.226547+00:00
-- url     : https://prove2.me/theorems/7cdcb513-c79a-5add-a377-97467bc72401
-- title:
--   Theorem 3.1 — FeasibleSubGAP with a β-approximate subroutine is β(1/√e − 1/2)-competitive
-- statement:
--   For the submodular generalized assignment problem in the random-order model, FeasibleSubGAP (Algorithm 2, sampling length $\lfloor n/\sqrt e\rfloor$) run with any fractional $\beta$-approximate subroutine is an $\alpha$-competitive randomized algorithm with
--   $$\alpha=\beta\Big(\frac1{\sqrt e}-\frac12\Big):$$
--   on every run its output $x$ is feasible for (1), and for every instance with $n$ items $\mathbb E[f(x)]\ge(\alpha-o(1))f(x^*)$, where the expectation is over the random arrival order, the coin, the agent draws and the subroutine's randomness, $x^*$ is optimal for (1), and the $o(1)$ depends only on $n$.
--
--   Differences from the source:
--   - encoding: assignments x ∈ {0,1}^{n×m}, items [n], agents [m] → sets of pairs Finset (Fin n × Fin m); items Fin n, agents Fin m; round ℓ is the 0-based index ℓ − 1 of π; reason: Lean convention; same instances
--   - reading: costs c_{i,j} (sign not stated) → 0 ≤ c_{i,j} in every instance (with B_j > 0 and c_{i,j} ≤ B_j); reason: the paper calls them costs and applies Markov's inequality to sums of them (proof of Lemma 3.3, p. 9); excluded case: negative costs
--   - reading: β, "the approximation" (range not stated) → 0 ≤ β ≤ 1; reason: β is the approximation ratio of a maximization subroutine; α = β(…) must lie in [0, 1] (p. 7)
--   - reading: "there exists an α-competitive randomized algorithm … where β is the approximation"  → the specific algorithm of the proof run with an arbitrary β-approximate subroutine is α-competitive; reason: the proof claims the result for that algorithm (p. 13, p. 16); an existence form over all algorithms would follow from β = 1 alone
--   - generalization: F(x̃(Q_ℓ)) ≥ β f(x*(Q_ℓ)) for the computed x̃ (p. 7) → E_x̃[F(x̃(Q))] ≥ β f(x*(Q)) over the subroutine's randomness, for every Q; reason: the proofs use only the expectation (pp. 9–11); the pointwise guarantee implies it, so the paper's subroutines are covered
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - encoding: o(1), a term vanishing as n → ∞ → a function ε : ℕ → ℝ with ε(n) → 0, chosen before the number of agents, the instance, the subroutine and β; reason: the paper's o(1) depends on n only (p. 7)
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Theorem 3.1, p. 7 (proof pp. 13–14)

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
open Filter Topology

namespace SubmodGAPRandOrder

/-- **Theorem 3.1** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Theorem 3.1, p. 7; proof pp. 13–14). FeasibleSubGAP (Algorithm 2,
sampling length `⌊n/√e⌋`) run with a fractional `β`-approximate subroutine is an `α`-competitive
randomized algorithm for the submodular generalized assignment problem in the random-order model,
with `α = β (1/√e − 1/2)`: on every run its output is feasible for (1), and on every instance with
`n` items `E[f(x)] ≥ (α − o(1)) f(x*)`.

**Formalization Note.** The algorithm is online by construction: in round `ℓ` it uses only `n`,
the budgets, the costs of the revealed items, the coin, its own draws and the subroutine, which is
local (`IsLocal`: it reads only the instance restricted to the revealed items) and depends on the
revealed *set*. Feasibility holds for every run `(π, X, j)` (every arrival order, coin and agent
draws). The `o(1)` is a function `ε(n) → 0` of the number of items only, chosen before `m`, the
instance, the subroutine and `β`. The expectation is over `gapRunDist`: the uniform arrival order,
the coin `X`, the agent draws and the subroutine's randomness. `f(x*) = I.opt` is the optimum of
the integer program (1). The subroutine
`sub` is a fractional `β`-approximate assignment subroutine (`IsApproxSubroutine`: local, feasible
for (2) on the revealed set, `E[F(x̃(Q))] ≥ β f(x*(Q))`), `0 ≤ β ≤ 1`. -/
theorem theorem_3_1 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (I : Instance n m) (sub : Subroutine n m) (β : ℝ), 0 ≤ β → β ≤ 1 →
        IsApproxSubroutine sub β →
        (∀ r : Run n (Fin m), I.Feasible (alg2Out I (gapThreshold n) r)) ∧
        (β * (1 / Real.sqrt (Real.exp 1) - 1 / 2) - ε n) * I.opt ≤
          expect (gapRunDist I sub (gapThreshold n))
            (fun r => I.f (alg2Out I (gapThreshold n) r)) := by sorry

end SubmodGAPRandOrder
