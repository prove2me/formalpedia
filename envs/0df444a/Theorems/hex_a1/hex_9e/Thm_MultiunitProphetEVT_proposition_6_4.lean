-- Prove2me | Theorems.hex_a1.hex_9e.Thm_MultiunitProphetEVT_proposition_6_4
-- name    : MultiunitProphetEVT.proposition_6_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:47.880303+00:00
-- url     : https://prove2.me/theorems/a19e018c-eb7f-514e-b9e6-ce8c845cdb7b
-- title:
--   Proposition 6.4 — Weibull case: $kx^*-V^{dp}(n,k)\sim\frac{v_k}{(1-\gamma)^\gamma}(x^*-F^{\leftarrow}(1-\frac1n))$ (corrected: non-degenerate extreme value condition)
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ in $D_\gamma$ with $\gamma<0$ and finite right end-point $x^*$. Then for every $k\ge1$,
--   $$V^{dp}(n,k)=kx^*-\frac{v_k}{(1-\gamma)^\gamma}\Big\{x^*-F^{\leftarrow}\Big(1-\frac1n\Big)\Big\}[1+o(1)]\qquad(n\to\infty),$$
--   where $\{v_k\}$ is obtained by the recursion of Theorem 3.1 at this $\gamma<0$ ($v_1=1$, $v_k-v_{k-1}$ the unique positive root of $x^{1/\gamma}+v_{k-1}x^{1/\gamma-1}-1=0$); its existence is part of the claim.
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - encoding: x* the finite end-point → a real xs with IsRightEndpoint μ xs; reason: Lean convention; the same point
--   - encoding: f = c·g·[1 + o(1)] as n → ∞ → (f − c·g) =o[atTop] g; reason: the same statement: c ≠ 0, and o(g) at points where g = 0 forces f = 0 there
--   - encoding: F←(1 − 1/n) → U μ n = sInf {x | 1 − 1/n ≤ cdf μ x}; reason: the paper's infimum for n ≥ 2 (level in (0,1)); only large n matter in atTop limits
--   - encoding: {v_k} obtained recursively as in Theorem 3.1 → ∃ v, IsVSeq γ v ∧ …; reason: IsVSeq determines v_k for every k ≥ 1 (v_1 = 1, v_k − v_{k−1} the unique positive root), so ∃ is the same as 'the sequence'; existence and uniqueness of the roots become part of the claim, as in the source
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 6.4, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- **Proposition 6.4** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Proposition 6.4, p. 12 (PDF 12)). Let `F` be a distribution
over `ℝ₊` satisfying the extreme value condition with `γ < 0` at a finite end-point `x*`. Then for
any `k ≥ 1`, `V^dp(n, k) = k x* − v_k/(1 − γ)^γ · {x* − F←(1 − 1/n)} [1 + o(1)]` as `n → ∞`,
with `{v_k}` obtained by the recursion of Theorem 3.1 (here at `γ < 0`).

**Formalization Note.** The finite end-point is a real `xs` with `IsRightEndpoint μ xs`.
`k x* − c·d_n·[1 + o(1)]` with `d_n = x* − U(n)` is `V^dp(n, k) − (k x* − c·d_n) = o(d_n)`.
The existence and uniqueness of the roots defining `{v_k}` at `γ < 0` is part of the claim. -/
theorem proposition_6_4 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ))
    (xs : ℝ) (hxs : IsRightEndpoint μ xs) :
    ∃ v : ℕ → ℝ, IsVSeq γ v ∧ ∀ k : ℕ, 1 ≤ k →
      (fun n : ℕ => dpVal μ n k - (k * xs - v k / (1 - γ) ^ γ * (xs - U μ n)))
        =o[atTop] (fun n : ℕ => xs - U μ n) := by sorry

end MultiunitProphetEVT
