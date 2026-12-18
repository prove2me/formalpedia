-- Prove2me | Theorems.hex_a7.hex_65.Thm_MultiunitProphetEVT_theorem_4_1
-- name    : MultiunitProphetEVT.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:49.790026+00:00
-- url     : https://prove2.me/theorems/a765482a-1424-5443-af6d-4e403f329650
-- title:
--   Theorem 4.1 — asymptotic competitive ratio of the CE heuristic (corrected: value $k/(k+1)$ at $\gamma=1$; non-degenerate extreme value condition)
-- statement:
--   Let $F$ be a continuous distribution over $\mathbb R_+$ with finite mean in $D_\gamma$. Then for every $k\ge1$ the ratio $V^{ce}(n,k)/\mu_{n,k}$ converges as $n\to\infty$ and
--   $$apx_k(F)=\begin{cases}\dfrac{\Gamma(k)\Gamma(k+1)}{\Gamma(k+1-\gamma)\Gamma(k+1+\gamma)}\displaystyle\sum_{r=1}^k\frac{\Gamma(r+\gamma)}{\Gamma(r+1)}r^{1-\gamma}, & \gamma\in(0,1),\\[4pt] 1, & \gamma\notin(0,1],\\[4pt] \dfrac k{k+1}, & \gamma=1.\end{cases}$$
--   The source states the value $1$ for every $\gamma\notin(0,1)$; at $\gamma=1$, where a finite mean is possible, the ratio is $k/(k+1)$ (see DISPROOF.md).
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - reading: the statement does not repeat continuity of F → Continuous (cdf μ); reason: Section 4's standing assumption 'Specifically, suppose F is continuous' (p. 8, PDF 8) governs every CE result
--   - encoding: no finite-mean hypothesis in the statement (V^dp, µ_{n,k}, V^ce read as numbers) → Integrable (fun x => x) μ; reason: excludes only laws with E[X] = ∞, for which V^dp(n,k), V^ce(n,k) and µ_{n,k} are +∞ and the quantities in the statement are undefined (Bochner's integral would return 0)
--   - encoding: apx_k(F) = lim_n V^ce(n,k)/µ_{n,k} given by (9) → Tendsto (fun n => ceVal μ n k / prophetVal μ n k) atTop (nhds value); reason: Lean convention: existence of the limit and its value
--   - correction: apx_k(F) = 1 for every γ ∉ (0, 1) → apx_k(F) = 1 for γ ∉ (0, 1], and apx_k(F) = k/(k+1) at γ = 1; reason: the source's case γ ≥ 1 relies on 'γ ≥ 1 occurs only when E[X] = ∞' (p. 5), false at γ = 1: F̄(x) = 1/(x log² x) has finite mean, and there V^ce(n,k) ∼ (k/(k+1))·n R(U(n)) while µ_{n,k} ∼ n R(U(n)), R(t) = ∫_t^∞ F̄ (the CE rule selects a uniform random k-subset of the arrival times); k/(k+1) is the γ → 1⁻ limit of formula (9) and Table 1's worst CE value at γ* = 0.999 (0.501, 0.667, 0.750, …); excluded cases: none
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 4.1, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Theorem 4.1** (corrected at `γ = 1`) (Kong and Murthy, Multiunit I.I.D. Prophet
Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 4.1, p. 8 (PDF 8)). Let
`F` be a (continuous) distribution over `ℝ₊` that satisfies the extreme value condition. Then for
every `k ≥ 1` the CE heuristic's asymptotic competitive ratio `apx_k(F) = lim_n V^ce(n, k)/µ_{n,k}`
exists and equals
`Γ(k)Γ(k+1)/(Γ(k+1−γ)Γ(k+1+γ)) · ∑_{r=1}^k Γ(r+γ)/Γ(r+1) · r^{1−γ}` if `γ ∈ (0, 1)`, and `1` if
`γ ∉ (0, 1]`; for `γ = 1` (finite mean) it equals `k/(k+1)`.

**Formalization Note.**
* Section 4's standing assumption "F is continuous" (p. 8) is a hypothesis; finite mean excludes
  only the laws (`γ > 1`, some `γ = 1`) for which `V^ce` and `µ_{n,k}` are `+∞`.
* Correction: the source states `apx_k(F) = 1` for every `γ ∉ (0, 1)`, relying on its claim
  (p. 5) that `γ ≥ 1` forces `E[X] = ∞`. That claim fails at `γ = 1` (tail `1/(x log² x)`), and
  there the CE ratio is `k/(k+1)`, the `γ → 1⁻` limit of the `(0, 1)` formula (and the value of
  Table 1's worst CE column at `γ* = 0.999`); see DISPROOF.md. The Lean statement keeps `1` for
  `γ ∉ (0, 1]` and gives `k/(k+1)` at `γ = 1`. -/
theorem theorem_4_1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (γ : ℝ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (k : ℕ) (hk : 1 ≤ k) :
    (γ ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop
        (nhds (Real.Gamma k * Real.Gamma ((k : ℝ) + 1) /
            (Real.Gamma ((k : ℝ) + 1 - γ) * Real.Gamma ((k : ℝ) + 1 + γ)) *
          ∑ r ∈ Finset.Icc 1 k,
            Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ)))) ∧
    (γ ∉ Ioc (0 : ℝ) 1 →
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop (nhds 1)) ∧
    (γ = 1 →
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop
        (nhds ((k : ℝ) / ((k : ℝ) + 1)))) := by sorry

end MultiunitProphetEVT
