-- Prove2me | Theorems.hex_c0.hex_e5.Thm_MultiunitProphetEVT_theorem_4_4
-- name    : MultiunitProphetEVT.theorem_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:51.213735+00:00
-- url     : https://prove2.me/theorems/c0e547eb-437b-5c13-a91b-154cd5adf7f2
-- title:
--   Theorem 4.4 — regret constant $c_\gamma$ of CE versus DP (corrected: $\gamma=1$ excluded; non-degenerate extreme value condition)
-- statement:
--   There is a function $\gamma\mapsto c_\gamma\in\mathbb R$, with $c_\gamma>0$ for $\gamma\in(0,1)$ and $c_\gamma=0$ for $\gamma\le0$, such that for every continuous distribution $F$ over $\mathbb R_+$ with finite mean in $D_\gamma$, $\gamma\in(0,1)$ or $\gamma\le0$:
--   $$\lim_{k\to\infty}\lim_{n\to\infty}\frac{V^{dp}(n,k)-V^{ce}(n,k)}{k^{-\gamma}F^{\leftarrow}(1-\frac1n)}=c_\gamma$$
--   (the inner limit exists for every $k\ge1$). Consequently, if $\gamma\in(0,1)$, then for every sufficiently large fixed $k$ the additional regret $V^{dp}(n,k)-V^{ce}(n,k)$ diverges to $+\infty$ as $n\to\infty$.
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - reading: the statement does not repeat continuity of F → Continuous (cdf μ); reason: Section 4's standing assumption 'Specifically, suppose F is continuous' (p. 8, PDF 8) governs every CE result
--   - encoding: c_γ, a constant attached to the index → one function c : ℝ → ℝ chosen before F; reason: c_γ depends on γ only (proof, PDF 29–30)
--   - reading: 'the additional regret is divergent' → ∃ k₀, ∀ k ≥ k₀, V^dp(n,k) − V^ce(n,k) → +∞ as n → ∞; reason: the proof (PDF 30): 'for any fixed sufficiently large k with α_k > β_k, the regret diverges as n → ∞'
--   - correction: every F with finite mean satisfying the extreme value condition (the dichotomy names c_γ for γ ∈ (0,1) and γ ≤ 0) → γ ∈ (0, 1) or γ ≤ 0; reason: the source assumes γ ≥ 1 forces E[X] = ∞ (p. 5); at γ = 1 a finite-mean law exists (F̄(x) = 1/(x log² x)) and there the inner limit is +∞ (V^dp − V^ce ∼ n R(U(n))/(k+1) ≫ U(n)), so no finite c_1 exists (DISPROOF.md); excluded cases: γ = 1
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 4.4, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Theorem 4.4** (corrected: `γ = 1` excluded) (Kong and Murthy, Multiunit I.I.D. Prophet
Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 4.4, p. 9 (PDF 9)). Let
`F` be a distribution over `ℝ₊` with finite mean that satisfies the extreme value condition.
Then `lim_{k→∞} lim_{n→∞} (V^dp(n, k) − V^ce(n, k))/(k^{−γ} F←(1 − 1/n)) = c_γ`, where `c_γ` is a
finite positive constant if `γ ∈ (0, 1)` and `c_γ = 0` if `γ ≤ 0`. Consequently, as `n → ∞`, the
CE heuristic's additional regret `V^dp(n, k) − V^ce(n, k)` is divergent if `γ ∈ (0, 1)`.

**Formalization Note.**
* `c_γ` is one function `c : ℝ → ℝ` of the index only, chosen before `F` (the paper's `c_γ`
  depends on `γ` alone); "finite" is `c γ ∈ ℝ`.
* The iterated limit: there is `ℓ` with `ℓ k = lim_n (V^dp(n, k) − V^ce(n, k))/(k^{−γ} U(n))` for
  every `k ≥ 1`, and `ℓ k → c γ`.
* "Divergent" (proof, PDF 30): for every sufficiently large fixed `k`,
  `V^dp(n, k) − V^ce(n, k) → +∞` as `n → ∞`.
* Section 4's standing assumption "F is continuous" (p. 8) is a hypothesis.
* Correction: the paper's dichotomy names `c_γ` only for `γ ∈ (0, 1)` and `γ ≤ 0`, relying on
  "γ ≥ 1 only when E[X] = ∞" (p. 5). At `γ = 1` a law with finite mean exists, and there the
  inner limit is `+∞` (DISPROOF.md); the Lean statement covers `γ ∈ (0, 1)` and `γ ≤ 0`. -/
theorem theorem_4_4 :
    ∃ c : ℝ → ℝ, (∀ γ : ℝ, γ ∈ Ioo (0 : ℝ) 1 → 0 < c γ) ∧ (∀ γ : ℝ, γ ≤ 0 → c γ = 0) ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Iio 0) = 0 →
        Continuous (fun x : ℝ => cdf μ x) → Integrable (fun x : ℝ => x) μ →
        ∀ γ : ℝ, BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ) → (γ ∈ Ioo (0 : ℝ) 1 ∨ γ ≤ 0) →
          (∃ ℓ : ℕ → ℝ,
            (∀ k : ℕ, 1 ≤ k →
              Tendsto (fun n : ℕ => (dpVal μ n k - ceVal μ n k) / ((k : ℝ) ^ (-γ) * U μ n))
                atTop (nhds (ℓ k))) ∧
            Tendsto ℓ atTop (nhds (c γ))) ∧
          (γ ∈ Ioo (0 : ℝ) 1 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
            Tendsto (fun n : ℕ => dpVal μ n k - ceVal μ n k) atTop atTop) := by sorry

end MultiunitProphetEVT
