-- Prove2me | Theorems.hex_d6.hex_d8.Thm_MultiunitProphetEVT_corollary_3_3
-- name    : MultiunitProphetEVT.corollary_3_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:31.631102+00:00
-- url     : https://prove2.me/theorems/d6d81a51-2ac4-514e-8b91-4f433901816b
-- title:
--   Corollary 3.3 — $ACR_k(F)\ge1-\frac{\log k}{8k}[1+\varepsilon]$ for $k\ge k_\varepsilon$ (corrected: non-degenerate extreme value condition)
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ with finite mean that satisfies the extreme value condition ($F\in D_\gamma$ for some $\gamma$). Then for every $\varepsilon>0$ there is $k_\varepsilon$ such that
--   $$ACR_k(F)\ge1-\frac{\log k}{8k}[1+\varepsilon]\qquad\text{for all }k\ge k_\varepsilon,$$
--   irrespective of the extreme value index $\gamma$.
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - encoding: no finite-mean hypothesis in the statement (V^dp, µ_{n,k}, V^ce read as numbers) → Integrable (fun x => x) μ; reason: excludes only laws with E[X] = ∞, for which V^dp(n,k), V^ce(n,k) and µ_{n,k} are +∞ and the quantities in the statement are undefined (Bochner's integral would return 0)
--   - encoding: ACR_k(F) as a number → every L with V^dp(n,k)/µ_{n,k} → L; reason: ACR_k(F) is defined as that limit (p. 6); Theorem 3.1 gives its existence, so the two readings agree
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Corollary 3.3, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Corollary 3.3** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Corollary 3.3, p. 7 (PDF 7)). Let `F` be a distribution over
`ℝ₊` that satisfies the extreme value condition. Then given any `ε > 0` there is `k_ε` with
`ACR_k(F) ≥ 1 − (log k)/(8k) · [1 + ε]` for all `k ≥ k_ε`, irrespective of the index `γ`.

**Formalization Note.** "Satisfies the extreme value condition" is `∃ γ, InD μ (evdCDF γ)`;
finite mean excludes only laws (`γ ≥ 1`) for which `ACR_k(F)` is undefined. `k_ε` is chosen
after `F` and `ε`, as in the source (its proof takes `k_ε = ⌈exp(8M/ε)⌉` with `M` from
Proposition 3.2); "irrespective of γ" refers to the form of the bound. `ACR_k(F)` is any limit
`L` of `V^dp(n, k)/µ_{n,k}`; `k ≥ 1` as everywhere in the paper. -/
theorem corollary_3_3 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ)
    (hEV : ∃ γ : ℝ, BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∀ ε : ℝ, 0 < ε → ∃ kε : ℕ, ∀ k : ℕ, kε ≤ k → 1 ≤ k → ∀ L : ℝ,
      Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop (nhds L) →
      1 - Real.log k / (8 * k) * (1 + ε) ≤ L := by sorry

end MultiunitProphetEVT
