-- Prove2me | Theorems.hex_8d.hex_60.Thm_MultiunitProphetEVT_corollary_4_3
-- name    : MultiunitProphetEVT.corollary_4_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:27.340817+00:00
-- url     : https://prove2.me/theorems/8d602a92-ef30-5e55-bb76-d68672675959
-- title:
--   Corollary 4.3 — $apx_k(F)\ge1-\frac{\log k}{8k}[1+\varepsilon]$ for $k\ge k'_\varepsilon$ (corrected: non-degenerate extreme value condition)
-- statement:
--   Let $F$ be a continuous distribution over $\mathbb R_+$ with finite mean that satisfies the extreme value condition. Then for every $\varepsilon>0$ there is $k'_\varepsilon$ such that
--   $$apx_k(F)\ge1-\frac{\log k}{8k}[1+\varepsilon]\qquad\text{for all }k\ge k'_\varepsilon,$$
--   irrespective of the extreme value index $\gamma$.
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - reading: the statement does not repeat continuity of F → Continuous (cdf μ); reason: Section 4's standing assumption 'Specifically, suppose F is continuous' (p. 8, PDF 8) governs every CE result
--   - encoding: no finite-mean hypothesis in the statement (V^dp, µ_{n,k}, V^ce read as numbers) → Integrable (fun x => x) μ; reason: excludes only laws with E[X] = ∞, for which V^dp(n,k), V^ce(n,k) and µ_{n,k} are +∞ and the quantities in the statement are undefined (Bochner's integral would return 0)
--   - encoding: apx_k(F) as a number → every L with V^ce(n,k)/µ_{n,k} → L; reason: apx_k(F) is defined as that limit (p. 8); Theorem 4.1 gives its existence, so the two readings agree
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Corollary 4.3, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Corollary 4.3** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Corollary 4.3, p. 9 (PDF 9)). Let `F` be a distribution over
`ℝ₊` that satisfies the extreme value condition. Then given any `ε > 0` there is `k'_ε` with
`apx_k(F) ≥ 1 − (log k)/(8k) · [1 + ε]` for all `k ≥ k'_ε`, irrespective of the index `γ`.

**Formalization Note.** `F` continuous (Section 4) is a hypothesis; finite mean excludes only laws
for which `apx_k(F)` is undefined. `k'_ε` is chosen after `F` and `ε` (the proof takes
`⌈exp(8M'/ε)⌉`); `apx_k(F)` is any limit `L` of `V^ce(n, k)/µ_{n,k}`; `k ≥ 1`. The statement is
also true at `γ = 1`, where `apx_k(F) = k/(k+1)` (see Theorem 4.1's correction), because
`1/(k+1) ≤ (log k)/(8k)` for all large `k`. -/
theorem corollary_4_3 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (hEV : ∃ γ : ℝ, BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∀ ε : ℝ, 0 < ε → ∃ kε : ℕ, ∀ k : ℕ, kε ≤ k → 1 ≤ k → ∀ L : ℝ,
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop (nhds L) →
      1 - Real.log k / (8 * k) * (1 + ε) ≤ L := by sorry

end MultiunitProphetEVT
