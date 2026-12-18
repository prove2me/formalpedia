-- Prove2me | Theorems.hex_6c.hex_ce.Thm_AnonPricingLarge_lower_bound_A1
-- name    : AnonPricingLarge.lower_bound_A1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:15:53.756739+00:00
-- url     : https://prove2.me/theorems/6cce8f91-fa9d-584e-9e2f-c46c1ca5e9d6
-- title:
--   Lower bound (Appendix A.1) — the large-market worst-case ratio is at least $2$ for every $k$, with the appendix's two-group instance
-- statement:
--   **Lower bound (Appendix A.1).** For every $k\ge1$ and every $\varepsilon\in(0,1]$, the worst-case ratio $\Gamma(k,\varepsilon)$ of $\mathrm{OPT}$ to $\mathrm{AP}$ over quasi-regular $\varepsilon$-large $k$-unit instances is at least $2$; consequently $\rho(k)\ge2$.
--
--   Moreover, the appendix's instance behaves as the appendix says. Put $\delta=1/m$, and let $I_m$ consist of $m$ agents with law $\mathrm{Tri}_{1/m,1/m^2}$ (agents $0,\dots,m-1$) and $m^{10}$ agents with law $\mathrm{Tri}_{1/(mk),1/m}$. Then $\mathrm{AP}_k(I_m)\le1$ for every $m\ge2$; for every $\varepsilon>0$, $I_m$ is $\varepsilon$-large for all large $m$; and $\mathrm{OPT}_k(I_m)\to2$ as $m\to\infty$.
--
--   Differences from the source:
--   - reading: 'the worst case gap … is at least 2, even under the large market assumption … The revenue gap is 2 in the limit' (instance family with δ → 0) → Γ(k, ε) ≥ 2 for every k ≥ 1 and ε ∈ (0, 1], and ρ(k) ≥ 2; reason: for each ε the instances with small δ are ε-large and their ratios approach 2, which is a bound on the supremum; the appendix's instance itself is the third clause
--   - reading: a 'sufficiently small constant δ ∈ (0, 1)', 'C_δ agents' with C_δ 'chosen such that by posting a price 1/δ to those agents, the expected number of items sold to those agents is δ', and '1/δ^10 agents' → δ = 1/m with m ≥ 2 (m → ∞ for δ → 0); C_δ = 1/δ = m agents with law Tri_{1/m,1/m²} and m^10 agents with law Tri_{1/(mk),1/m}; AP ≤ 1 for m ≥ 2, eventually ε-large for every ε > 0, OPT → 2; reason: each first-group agent accepts the price 1/δ with probability δ² (the atom at its cap 1/δ), so the expected number of acceptances is C_δ·δ² and C_δ = 1/δ; an instance has an integer number of agents, and δ = 1/m makes both counts integers; 'δ → 0' is m → ∞
--   - reading: the large market assumption 'in the limit of ε → 0' (pp. 6–7) → ρ(k) = inf over ε ∈ (0, 1] of the supremum of OPT/AP over ε-large instances; reason: an ε-large market is ε'-large for ε' ≥ ε, so the supremum is non-decreasing in ε and its limit as ε → 0⁺ is the infimum
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: the ratio OPT(F)/AP(F) over every instance → only instances with 0 < AP(F) and OPT(F) < ∞ enter the ratio; reason: nondegeneracy: the ratio is undefined when AP(F) = 0 (all values 0) and is ∞/∞ when OPT(F) = ∞
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: monopoly revenue R_i(q*_i) = max_q q·v_i(q) (Definition 3) → QuerySampleRev.rStar (F_i) = sup_{p ≥ 0} p·Pr[v_i ≥ p]; reason: the maximum of the revenue curve equals the supremum of price revenues for a value law; the supremum also gives r* for Tri with q* = 0, whose maximum is not attained (footnote 2)
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Appendix A.1, pp. 21–22

import Mathlib
import Definitions.hex_61.hex_69.Def_AnonPricingLarge_worstRatio
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Lower bound (Appendix A.1): the gap is at least 2 even in large markets.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Appendix
A.1, pp. 21–22: "we show that the worst case gap between anonymous pricing and the optimal revenue is at least 2,
even under the large market assumption" (two groups of triangular agents, `Tri_{δ,δ²}` and `Tri_{δ/k,δ}`, "The
revenue gap is 2 in the limit").

For every `k ≥ 1` and every `ε ∈ (0, 1]`, the worst-case ratio over quasi-regular `ε`-large instances is at least
`2`; consequently `ρ(k) ≥ 2`. Moreover the appendix's instance does what the appendix says: with `δ = 1/m`, the
instance `I_m` of `C_δ = 1/δ = m` agents with law `Tri_{δ,δ²}` and `1/δ^{10} = m^{10}` agents with law `Tri_{δ/k,δ}`
has anonymous-pricing revenue at most `1` (for `m ≥ 2`, i.e. `δ ∈ (0, 1)`), is `ε`-large for every `ε > 0` once `m` is
large, and has optimal revenue tending to `2` as `m → ∞` (`δ → 0`).

**Formalization Note.** "At least 2 in the limit `δ → 0`" is a statement about the supremum: for each `ε` the
instances with small `δ` are `ε`-large and their ratios approach `2` (first two clauses). The third clause states the
appendix's instance with `δ = 1/m`: "`C_δ` is chosen such that by posting a price `1/δ` to those agents, the expected
number of items sold to those agents is `δ`" is read as `C_δ · δ² = δ` (each such agent accepts `1/δ` with probability
`δ²`), so `C_δ = 1/δ`, and `δ = 1/m` makes both agent counts integers, as an instance requires. Agents `0, …, m − 1`
form the first group. -/
theorem lower_bound_A1 :
    (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 2 ≤ worstRatio k ε) ∧
    (∀ k : ℕ, 1 ≤ k → 2 ≤ rho k) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ F : (m : ℕ) → Fin (m + m ^ 10) → ProbabilityMeasure ℝ,
      (∀ (m : ℕ) (i : Fin (m + m ^ 10)), (F m i : Measure ℝ) =
        if (i : ℕ) < m then triLaw (1 / (m : ℝ)) (1 / (m : ℝ) ^ 2)
        else triLaw (1 / ((m : ℝ) * k)) (1 / (m : ℝ))) →
      (∀ m : ℕ, 2 ≤ m → AP k (F m) ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, IsEpsLarge k ε (F m)) ∧
      Tendsto (fun m => OPT k (F m)) atTop (𝓝 2)) := by sorry

end AnonPricingLarge
