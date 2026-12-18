-- Prove2me | Theorems.hex_9b.hex_2e.Thm_MultiunitProphetEVT_proposition_6_9
-- name    : MultiunitProphetEVT.proposition_6_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:49.718583+00:00
-- url     : https://prove2.me/theorems/9b2e402d-f3b5-57c4-bde3-f03c8599ab24
-- title:
--   Proposition 6.9 — CE, Gumbel case: $V^{ce}(n,k)\sim kF^{\leftarrow}(1-\frac1n)$ (corrected: non-degenerate extreme value condition)
-- statement:
--   Let $F$ be a continuous distribution over $\mathbb R_+$ in $D_0$. Then for every $k\ge1$,
--   $$V^{ce}(n,k)=k\,F^{\leftarrow}\Big(1-\frac1n\Big)[1+o(1)]\qquad(n\to\infty).$$
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - reading: the statement does not repeat continuity of F → Continuous (cdf μ); reason: Section 4's standing assumption 'Specifically, suppose F is continuous' (p. 8, PDF 8) governs every CE result
--   - encoding: f = c·g·[1 + o(1)] as n → ∞ → (f − c·g) =o[atTop] g; reason: the same statement: c ≠ 0, and o(g) at points where g = 0 forces f = 0 there
--   - encoding: F←(1 − 1/n) → U μ n = sInf {x | 1 − 1/n ≤ cdf μ x}; reason: the paper's infimum for n ≥ 2 (level in (0,1)); only large n matter in atTop limits
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 6.9, p. 14 (PDF 14)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- **Proposition 6.9** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Proposition 6.9, p. 14 (PDF 14)). Let `F` be a distribution
over `ℝ₊` satisfying the extreme value condition with `γ = 0`. Then for any `k ≥ 1`,
`V^ce(n, k) = k F←(1 − 1/n) [1 + o(1)]` as `n → ∞`.

**Formalization Note.** `F` continuous (Section 4, p. 8) is a hypothesis; `[1 + o(1)]` is
`V^ce(n, k) − k U(n) = o(U(n))`. Finite mean is implied (Gumbel domain, `F` over `ℝ₊`). -/
theorem proposition_6_9 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x))
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ => ceVal μ n k - k * U μ n) =o[atTop] (fun n : ℕ => U μ n) := by sorry

end MultiunitProphetEVT
