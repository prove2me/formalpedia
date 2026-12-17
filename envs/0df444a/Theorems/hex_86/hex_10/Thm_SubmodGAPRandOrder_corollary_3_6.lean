-- Prove2me | Theorems.hex_86.hex_10.Thm_SubmodGAPRandOrder_corollary_3_6
-- name    : SubmodGAPRandOrder.corollary_3_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:12.227056+00:00
-- url     : https://prove2.me/theorems/86108291-0b11-52af-ad93-a84661b713bb
-- title:
--   Corollary 3.6 — large markets: (1 − 1/e)(2/√e − 1)- and (2/√e − 1)-competitive algorithms
-- statement:
--   For the submodular generalized assignment problem in the random-order model and large markets ($m\,f(\mathbf 1_{i,j})/f(x^*)\in o_n(1)$ for all items $i$ and agents $j$), the large-markets algorithm (the budget-respecting part of FeasibleSubGAP, i.e. Algorithm 2 with $X=1$, sampling length $\lfloor n/\sqrt e\rfloor$) is feasible on every run and
--   1. with any local $(1-\frac1e)$-approximate subroutine for the relaxation (2) (polynomial, via continuous greedy) is $\alpha$-competitive with $\alpha=(1-\frac1e)(\frac2{\sqrt e}-1)$;
--   2. with a suitable local subroutine is $\alpha$-competitive with $\alpha=\frac2{\sqrt e}-1$.
--
--   Quantitatively: there is $\varepsilon(n)\to0$ such that for every instance and every $\delta\ge0$ with $m\,f(\{(i,j)\})\le\delta f(x^*)$ for all $i,j$, $\mathbb E[f(x)]\ge(\alpha-\varepsilon(n)-\delta)f(x^*)$; under the large-markets assumption $\delta=\delta_n\to0$, which is the paper's $\mathbb E[f(x)]\ge(\alpha-o(1))f(x^*)$.
--
--   Differences from the source:
--   - encoding: assignments x ∈ {0,1}^{n×m}, items [n], agents [m] → sets of pairs Finset (Fin n × Fin m); items Fin n, agents Fin m; round ℓ is the 0-based index ℓ − 1 of π; reason: Lean convention; same instances
--   - reading: costs c_{i,j} (sign not stated) → 0 ≤ c_{i,j} in every instance (with B_j > 0 and c_{i,j} ≤ B_j); reason: the paper calls them costs and applies Markov's inequality to sums of them (proof of Lemma 3.3, p. 9); excluded case: negative costs
--   - generalization: large markets: m f(1_{i,j})/f(x*) ∈ o_n(1), conclusion E[f(x)] ≥ (α − o(1)) f(x*) → every instance and every δ ≥ 0 with m·f({(i,j)}) ≤ δ·f(x*) for all i, j: E[f(x)] ≥ (α − ε(n) − δ) f(x*); reason: along a large-markets sequence δ = δ_n → 0, giving the source's claim; the bound also holds outside large markets
--   - reading: "run only the part of the algorithm that assigns all items as long as the budget constraints of each agent are not violated" (p. 14) → the output x of Algorithm 2 with the coin fixed to X = 1 (lmOut); reason: the paper gives no pseudocode; this is the budget-respecting part of FeasibleSubGAP, the only algorithm the corollary's argument ("lose the m items last assigned to each agent") applies to
--   - reading: "a polynomial α-competitive randomized algorithm" with α = (1 − 1/e)·(…) → the algorithm run with any local subroutine that is a (1 − 1/e)-approximation for the relaxation on the revealed items achieves the ratio; the running time is not formalized; reason: the paper has no machine model; polynomial time rests on Lemma 2.2, quoted from [7] and excluded
--   - generalization: "an α-competitive randomized algorithm" exists → there is a local subroutine with which the paper's algorithm achieves the ratio; reason: that algorithm with a local subroutine is a random-order online algorithm, so the source's existence claim follows
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - encoding: o(1), a term vanishing as n → ∞ → a function ε : ℕ → ℝ with ε(n) → 0, chosen before the number of agents, the instance, the subroutine and β; reason: the paper's o(1) depends on n only (p. 7)
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Corollary 3.6, p. 14

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
open Filter Topology

namespace SubmodGAPRandOrder

/-- **Corollary 3.6** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Corollary 3.6, p. 14). For the submodular generalized assignment
problem in the random-order model and large markets: (1) there exists a (polynomial) `α`-competitive
randomized algorithm with `α = (1 − 1/e)(2/√e − 1)`; (2) there exists an `α`-competitive randomized
algorithm with `α = 2/√e − 1`.

**Formalization Note.** The algorithm is the paper's large-markets algorithm (p. 14): the
budget-respecting part of FeasibleSubGAP, i.e. Algorithm 2 with the coin fixed to `X = 1`
(`lmOut`), with sampling length `⌊n/√e⌋`; it is feasible on every run. The large-markets hypothesis `m f(1_{{i,j}})/f(x*) ∈ o_n(1)` is made quantitative: for every
`δ ≥ 0` with `m · f({{(i,j)}}) ≤ δ · f(x*)` for all `i, j`, the bound holds with `− δ` added to the
ratio. Along any sequence of instances with `n → ∞` satisfying the large-markets assumption one may
take `δ = δ_n → 0`, which gives the paper's `E[f(x)] ≥ (α − o(1)) f(x*)`. Clause (1) is stated for
every local `(1 − 1/e)`-approximate subroutine for the relaxation (2) ("polynomial" is not
formalized; it rests on the quoted Lemma 2.2); clause (2) asserts a local subroutine for every
`n, m`. Each `o(1)` is a function `ε(n) → 0` of `n` only. -/
theorem corollary_3_6 :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (I : Instance n m) (sub : Subroutine n m),
        IsRelaxApproxSubroutine sub (1 - 1 / Real.exp 1) → ∀ δ : ℝ, 0 ≤ δ →
        (∀ i j, (m : ℝ) * I.f {(i, j)} ≤ δ * I.opt) →
        (∀ r : Run n (Fin m), I.Feasible (lmOut I (gapThreshold n) r)) ∧
        ((1 - 1 / Real.exp 1) * (2 / Real.sqrt (Real.exp 1) - 1) - ε n - δ) * I.opt ≤
          expect (gapRunDist I sub (gapThreshold n))
            (fun r => I.f (lmOut I (gapThreshold n) r))) ∧
    (∃ sub : (n m : ℕ) → Subroutine n m, (∀ n m, IsLocal (sub n m)) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ (n m : ℕ) (I : Instance n m) (δ : ℝ), 0 ≤ δ →
          (∀ i j, (m : ℝ) * I.f {(i, j)} ≤ δ * I.opt) →
          (∀ r : Run n (Fin m), I.Feasible (lmOut I (gapThreshold n) r)) ∧
          (2 / Real.sqrt (Real.exp 1) - 1 - ε n - δ) * I.opt ≤
            expect (gapRunDist I (sub n m) (gapThreshold n))
              (fun r => I.f (lmOut I (gapThreshold n) r))) := by sorry

end SubmodGAPRandOrder
