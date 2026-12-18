-- Prove2me | Theorems.hex_92.hex_da.Thm_AutobidInapprox_theorem_4_9
-- name    : AutobidInapprox.theorem_4_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:53.527095+00:00
-- url     : https://prove2.me/theorems/92da604e-8a5f-505d-a55e-0db901c6e8b5
-- title:
--   Theorem 4.9 — 2e/(2e−1) welfare inapproximability for responsive learning sequences (corrected: Definition 4.7 for Definition 4.1)
-- statement:
--   For every constant $\varepsilon>0$ there are fixed constants $\alpha_0,\beta_0,\mu_0>0$ such that for all fixed $\alpha\in(0,\alpha_0]$, $\beta\in(0,\beta_0]$, and $\mu\in(0,\mu_0]$: there is $s>0$ such that it is NP-hard to distinguish plain instances that, for every $T\ge1$, have an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7) with average welfare at least $\max\big(1,\frac{2e}{2e-1}-\varepsilon\big)s$, from those in which every such sequence has average welfare below $s$.
--
--   Differences from the source:
--   - correction: "(α, β, μ)-approximate responsive learning sequence per Definition 4.1" → Definition 4.7 (IsResponsive); reason: Definition 4.1 defines only β-approximate time-average RoS sequences; the (α, β, μ)-responsive learning sequence is Definition 4.7 (p. 21), introduced for this theorem, and the proof uses its Items 2-3
--   - encoding: "computing a sequence … whose revenue/welfare approximates the optimal one within ρ is NP-hard" → there is s > 0 such that it is NP-hard to distinguish instances that for every T ≥ 1 have such a sequence with average objective ≥ max(1, ρ)·s from instances where every such sequence of any length has average objective < s; reason: the proof's completeness (an equilibrium, any T) and soundness (every sequence, every T) give this gap; it covers both readings of T (input or free)
--   - encoding: an autobidding instance (N = [n], S = [k], values v_ij, bound M) given to an algorithm → Code: n ≥ 1, k, rational M ≥ 1, nonnegative rational values, written in self-delimiting binary; no reserve prices; reason: NP-hardness needs a finite encoding; the reduction outputs rational data
--   - reading: "sufficiently small α > 0, β > 0, and μ > 0" → ∃ fixed α₀, β₀, μ₀ > 0, chosen after ε and before the input and algorithm, covering all positive α ≤ α₀, β ≤ β₀, μ ≤ μ₀; reason: this is the ordinary uniform quantifier order of “sufficiently small”
--   - reading: approximation factor ρ (ρ ≥ 1 in (3), p. 9) → factor max(1, ρ); a factor ≤ 1 asks for the optimum itself; reason: an approximation factor below 1 is not meaningful; hardness at factor 1 follows from any larger gap
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorem 4.9, p. 22 (PDF 24); proof pp. 34-36 (PDF 36-38)

import Mathlib
import Definitions.hex_e4.hex_cb.Def_AutobidInapprox_SeqProblems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Theorem 4.9** (arXiv:2602.09110v1, pp. 22, 34-36; corrected: Definition 4.7 for the printed
"Definition 4.1"). For every constant `ε > 0` and all sufficiently small `α > 0`, `β > 0`, `μ > 0`,
computing an `(α, β, μ)`-approximate responsive learning sequence (Definition 4.7) whose welfare
approximates the optimal one within a factor `2e/(2e − 1) − ε` is NP-hard. "Sufficiently small":
there are fixed constants `α₀, β₀, μ₀ > 0`, all chosen after `ε` and before the input and algorithm;
every positive `α ≤ α₀`, `β ≤ β₀`, and `μ ≤ μ₀` is covered. -/
theorem theorem_4_9 (ε : ℝ) (hε : 0 < ε) :
    ∃ α₀ β₀ μ₀ : ℝ, 0 < α₀ ∧ 0 < β₀ ∧ 0 < μ₀ ∧
      ∀ α β μ : ℝ, 0 < α → α ≤ α₀ → 0 < β → β ≤ β₀ → 0 < μ → μ ≤ μ₀ →
        SeqWelfareHard (2 * Real.exp 1 / (2 * Real.exp 1 - 1) - ε) α β μ := by sorry

end AutobidInapprox
