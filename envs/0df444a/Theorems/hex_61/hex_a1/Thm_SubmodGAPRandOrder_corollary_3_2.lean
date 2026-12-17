-- Prove2me | Theorems.hex_61.hex_a1.Thm_SubmodGAPRandOrder_corollary_3_2
-- name    : SubmodGAPRandOrder.corollary_3_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:38.064629+00:00
-- url     : https://prove2.me/theorems/61a14729-6e5d-516d-be8b-7c98f3b2436c
-- title:
--   Corollary 3.2 — (1 − 1/e)(1/√e − 1/2)- and (1/√e − 1/2)-competitive algorithms for submodular GAP
-- statement:
--   The submodular generalized assignment problem in the random-order model admits
--   1. a (polynomial) $\alpha$-competitive randomized algorithm with $\alpha=(1-\frac1e)(\frac1{\sqrt e}-\frac12)$: FeasibleSubGAP run with any local subroutine that is a $(1-\frac1e)$-approximation for the relaxation (2) on the revealed items (as the continuous greedy algorithm) is feasible on every run and earns $\mathbb E[f(x)]\ge(\alpha-o(1))f(x^*)$; and
--   2. an $\alpha$-competitive randomized algorithm with $\alpha=\frac1{\sqrt e}-\frac12$: there is a local subroutine with which FeasibleSubGAP is feasible on every run and earns $\mathbb E[f(x)]\ge(\alpha-o(1))f(x^*)$.
--
--   Each $o(1)$ depends only on the number of items.
--
--   Differences from the source:
--   - encoding: assignments x ∈ {0,1}^{n×m}, items [n], agents [m] → sets of pairs Finset (Fin n × Fin m); items Fin n, agents Fin m; round ℓ is the 0-based index ℓ − 1 of π; reason: Lean convention; same instances
--   - reading: costs c_{i,j} (sign not stated) → 0 ≤ c_{i,j} in every instance (with B_j > 0 and c_{i,j} ≤ B_j); reason: the paper calls them costs and applies Markov's inequality to sums of them (proof of Lemma 3.3, p. 9); excluded case: negative costs
--   - reading: "a polynomial α-competitive randomized algorithm" with α = (1 − 1/e)·(…) → the algorithm run with any local subroutine that is a (1 − 1/e)-approximation for the relaxation on the revealed items achieves the ratio; the running time is not formalized; reason: the paper has no machine model; polynomial time rests on Lemma 2.2, quoted from [7] and excluded
--   - generalization: "an α-competitive randomized algorithm" exists → there is a local subroutine with which the paper's algorithm achieves the ratio; reason: that algorithm with a local subroutine is a random-order online algorithm, so the source's existence claim follows
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - encoding: o(1), a term vanishing as n → ∞ → a function ε : ℕ → ℝ with ε(n) → 0, chosen before the number of agents, the instance, the subroutine and β; reason: the paper's o(1) depends on n only (p. 7)
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Corollary 3.2, p. 7

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
open Filter Topology

namespace SubmodGAPRandOrder

/-- **Corollary 3.2** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Corollary 3.2, p. 7). The submodular generalized assignment
problem in the random-order model admits (1) a (polynomial) `α`-competitive randomized algorithm
with `α = (1 − 1/e)(1/√e − 1/2)`, and (2) an `α`-competitive randomized algorithm with
`α = 1/√e − 1/2`.

**Formalization Note.** Clause (1): FeasibleSubGAP run with any local subroutine that is a
`(1 − 1/e)`-approximation for the relaxation (2) on the revealed items (`IsRelaxApproxSubroutine`,
the guarantee of the continuous greedy algorithm, Lemma 2.2 quoted from [7]) is feasible on every
run and `E[f(x)] ≥ ((1 − 1/e)(1/√e − 1/2) − o(1)) f(x*)`. "Polynomial" is not formalized: the paper
has no machine model and its running time rests on the quoted Lemma 2.2. Clause (2): there is a
local subroutine (for every `n, m`) with which FeasibleSubGAP is feasible on every run and
`E[f(x)] ≥ (1/√e − 1/2 − o(1)) f(x*)`; FeasibleSubGAP with a local subroutine is a randomized
online algorithm in the random-order model. Each `o(1)` is a function `ε(n) → 0` of `n` only. -/
theorem corollary_3_2 :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (I : Instance n m) (sub : Subroutine n m),
        IsRelaxApproxSubroutine sub (1 - 1 / Real.exp 1) →
        (∀ r : Run n (Fin m), I.Feasible (alg2Out I (gapThreshold n) r)) ∧
        ((1 - 1 / Real.exp 1) * (1 / Real.sqrt (Real.exp 1) - 1 / 2) - ε n) * I.opt ≤
          expect (gapRunDist I sub (gapThreshold n))
            (fun r => I.f (alg2Out I (gapThreshold n) r))) ∧
    (∃ sub : (n m : ℕ) → Subroutine n m, (∀ n m, IsLocal (sub n m)) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ (n m : ℕ) (I : Instance n m),
          (∀ r : Run n (Fin m), I.Feasible (alg2Out I (gapThreshold n) r)) ∧
          (1 / Real.sqrt (Real.exp 1) - 1 / 2 - ε n) * I.opt ≤
            expect (gapRunDist I (sub n m) (gapThreshold n))
              (fun r => I.f (alg2Out I (gapThreshold n) r))) := by sorry

end SubmodGAPRandOrder
