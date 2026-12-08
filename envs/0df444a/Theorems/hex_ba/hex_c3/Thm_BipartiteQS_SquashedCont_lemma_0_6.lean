-- Prove2me | Theorems.hex_ba.hex_c3.Thm_BipartiteQS_SquashedCont_lemma_0_6
-- name    : BipartiteQS.SquashedCont.lemma_0_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:08.245488+00:00
-- url     : https://prove2.me/theorems/bac309ad-f0aa-5db1-a84f-00f65009fdb0
-- title:
--   Lemma 0.6 (Fannes' inequality) — $|S(\rho)-S(\sigma)|\le2\epsilon\log d+\mu(\epsilon)$ for $\delta(\rho,\sigma)\le\epsilon$ (corrected: $\epsilon\le1$ or the bound is at least $\log d$)
-- statement:
--   Let $\rho$ and $\sigma$ be states on a $d$-dimensional Hilbert space and let $\epsilon$ satisfy $\delta(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1\le\epsilon$, where either $\epsilon\le1$ or $\log d\le2\epsilon\log d+\mu(\epsilon)$. Then
--   $$|S(\rho)-S(\sigma)|\le 2\epsilon\log d+\mu(\epsilon),\qquad \mu(x)=\min\{-x\log x,\tfrac1e\},$$
--   where $S$ is the von Neumann entropy and all logarithms are to base 2.
--
--   Differences from the source:
--   - correction: δ(ρ, σ) ≤ ε for every ε, with μ(ε) = min{−ε log ε, 1/e} (Lemma 0.6, p. xxi) → hypothesis ε ≤ 1 ∨ log d ≤ 2ε log d + μ(ε) added; reason: for ε > 1, −ε log ε < 0 and the claim can fail: d = 1, ρ = σ = (1), ε = 2 gives |S(ρ) − S(σ)| = 0 > 2·2·log 1 + min{−2 log 2, 1/e} = −2; for ε > 1 the printed claim holds for all states of dimension d iff 2ε log d + μ(ε) ≥ log d (S ∈ [0, log d], and a pure state against the maximally mixed one has δ = 1 − 1/d < ε and |ΔS| = log d), so the hypothesis excludes exactly the failing cases; on [0, 1] a numerical check against the sharp Fannes–Audenaert bound δ log(d−1) + h(δ) (d ≤ 300 and d = 10^3…10^8, grid 1/4000) confirms the printed inequality; excluded cases: ε > 1 with 2ε log d + μ(ε) < log d only
--   - encoding: ρ and σ supported on a d-dimensional Hilbert space → density matrices on ℂ^ι with d = |ι|; reason: states supported in a d-dimensional subspace restrict to it without changing S or δ; same instances
--   - encoding: log, μ with logarithm to base 2 (p. xviii) → Real.logb 2; μ(0) = min{0, 1/e} = 0; reason: Lean convention; same values
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 0.6, p. xxi

import Mathlib
import Definitions.hex_d2.hex_cd.Def_BipartiteQS_SquashedCont_Basic

namespace BipartiteQS.SquashedCont

open QAlgorithms

/-- Lemma 0.6 (Fannes' inequality [Fan73]), p. xxi (corrected: `ε ≤ 1` or the bound is at least
`log d`): if `ρ, σ` are states on a `d`-dimensional Hilbert space (`d = |ι|`) with `δ(ρ, σ) ≤ ε`,
then `|S(ρ) − S(σ)| ≤ 2ε log d + μ(ε)`, `μ(x) = min{−x log x, 1/e}`, logs to base 2. The printed
lemma fails exactly for `ε > 1` with `2ε log d + μ(ε) < log d` (e.g. `d = 1`, `ε = 2`); those
cases alone are excluded. -/
theorem lemma_0_6 {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (ε : ℝ)
    (hε : ε ≤ 1 ∨
      Real.logb 2 (Fintype.card ι : ℝ) ≤ 2 * ε * Real.logb 2 (Fintype.card ι : ℝ) + fannesMu ε)
    (hδ : traceDist ρ σ ≤ ε) :
    |vnEntropy ρ - vnEntropy σ| ≤ 2 * ε * Real.logb 2 (Fintype.card ι : ℝ) + fannesMu ε := by sorry

end BipartiteQS.SquashedCont
