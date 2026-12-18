-- Prove2me | Theorems.hex_a0.hex_94.Thm_AutobidInapprox_theorem_4_5
-- name    : AutobidInapprox.theorem_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:47.498372+00:00
-- url     : https://prove2.me/theorems/a09400e1-392f-5165-87ca-8a976b16aff8
-- title:
--   Theorem 4.5 — e/(e−1) revenue inapproximability under time-average RoS constraints
-- statement:
--   For every constant $\varepsilon>0$ there is a fixed constant $\beta_0>0$ such that for every fixed $\beta\in(0,\beta_0]$: there is $s>0$ such that it is NP-hard to distinguish plain instances that, for every $T\ge1$, have a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints with average revenue at least $\max\big(1,\frac{e}{e-1}-\varepsilon\big)s$, from those in which every such sequence has average revenue below $s$.
--
--   Differences from the source:
--   - encoding: "computing a sequence … whose revenue/welfare approximates the optimal one within ρ is NP-hard" → there is s > 0 such that it is NP-hard to distinguish instances that for every T ≥ 1 have such a sequence with average objective ≥ max(1, ρ)·s from instances where every such sequence of any length has average objective < s; reason: the proof's completeness (an equilibrium, any T) and soundness (every sequence, every T) give this gap; it covers both readings of T (input or free)
--   - encoding: an autobidding instance (N = [n], S = [k], values v_ij, bound M) given to an algorithm → Code: n ≥ 1, k, rational M ≥ 1, nonnegative rational values, written in self-delimiting binary; no reserve prices; reason: NP-hardness needs a finite encoding; the reduction outputs rational data
--   - reading: "a sufficiently small β > 0" → ∃ fixed β₀ > 0, chosen after ε and before the input and algorithm, covering every fixed 0 < β ≤ β₀; reason: this is the ordinary quantifier order of “for sufficiently small β”; β is a parameter of Definition 4.1, not an instance-dependent function
--   - reading: approximation factor ρ (ρ ≥ 1 in (3), p. 9) → factor max(1, ρ); a factor ≤ 1 asks for the optimum itself; reason: an approximation factor below 1 is not meaningful; hardness at factor 1 follows from any larger gap
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorem 4.5, p. 20 (PDF 22); proof pp. 32-33 (PDF 34-35)

import Mathlib
import Definitions.hex_e4.hex_cb.Def_AutobidInapprox_SeqProblems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Theorem 4.5** (arXiv:2602.09110v1, p. 20). For every constant `ε > 0` and every sufficiently small
`β > 0`, computing a second-price sequence of multipliers satisfying the `β`-approximate time-average
RoS constraints (Definition 4.1) whose revenue approximates the optimal one within a factor
`e/(e − 1) − ε` is NP-hard. "Sufficiently small" is a fixed positive bound `β₀`, chosen after `ε`
and before the input and algorithm; every fixed slack `0 < β ≤ β₀` is covered. -/
theorem theorem_4_5 (ε : ℝ) (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
      SeqRevenueHard (Real.exp 1 / (Real.exp 1 - 1) - ε) β := by sorry

end AutobidInapprox
