-- Prove2me | Theorems.hex_7d.hex_33.Thm_AnonPricingLarge_proposition_3
-- name    : AnonPricingLarge.proposition_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:40.825536+00:00
-- url     : https://prove2.me/theorems/7d3376c9-822d-5189-a03b-6370c9d8a15e
-- title:
--   Proposition 3 — $(1-\delta j)\widehat D_j\le D_j\le(1+2\delta j)\widehat D_j$ and $D_j-\widehat D_j\to0$ as $\varepsilon\to0$ (corrected: $\delta\ge0$; middle clause is Corollary 2)
-- statement:
--   **Proposition 3.** (a) Let $F_1,\dots,F_n$ be independent laws on $\mathbb R$, $j\ge1$, $0\le\delta\le\frac1{4j}$ and $p>0$. If $F_i(p)=\Pr[v_i\le p]\ge1-\delta$ for all $i$, then
--   $$(1-\delta j)\,\widehat D_j(p)\ \le\ D_j(p)\ \le\ (1+2\delta j)\,\widehat D_j(p).$$
--   (c) Let $k\ge1$, $j\in[k]$, $p\ge\frac1k$, and let $F^{(m)}$ be instances of quasi-regular value distributions with $\mathrm{AP}_k(F^{(m)})=1$ and $\mathrm{OPT}_k(F^{(m)})<\infty$ that are $\varepsilon_m$-large, $\varepsilon_m\in(0,1]$, $\varepsilon_m\to0$. Then $D^{(m)}_j(p)-\widehat D^{(m)}_j(p)\to0$.
--
--   Differences from the source:
--   - generalization: F_i the agents' value distributions (on ℝ_+), j ∈ [k] → clause (a) for arbitrary independent probability measures on ℝ and every j ≥ 1; reason: the proof uses only independence and F_i(p) ≥ 1 − δ; value laws and j ∈ [k] for some k ≥ 1 are special cases
--   - correction: 'In a ε-large market, for any p ≥ 1/k, we have F_i(p) ≥ 1 − εk² log k' → not restated here; the corrected bound F_i(p) ≥ 1 − ε·k·L (L bounding OPT under AP = 1) is corollary_2; reason: typo for Corollary 2's 1 − ε·γk log k (the proof of Corollary 2, p. 21, gives εγk log k; εk² log k holds only when γ ≤ k); excluded cases: none, the clause is covered by the Corollary 2 milestone
--   - reading: 'In the limit where ε → 0, we have D_j(p) = D̂_j(p) for all j ∈ [k]' → sequence statement: for instances normalized by AP = 1 that are ε_m-large with ε_m → 0, D_j(p) − D̂_j(p) → 0, for p ≥ 1/k; reason: the clause is a limit; the Section 3 normalization AP(F) = 1 (p. 7) and the preceding sentence's range p ≥ 1/k fix its setting
--   - correction: 'any parameter δ ≤ 1/(4j)' → 0 ≤ δ ≤ 1/(4j); reason: δ bounds the probabilities 1 − F_i(p) and is non-negative; for δ < 0 the hypothesis F_i(p) ≥ 1 − δ > 1 is unsatisfiable when n ≥ 1, and for n = 0 (D_j = D̂_j = 1) the printed lower bound (1 − δj) ≤ 1 fails (DISPROOF.md); excluded cases: δ < 0, which for n ≥ 1 are vacuous and for n = 0 false
--   - encoding: ε-large market (OPT(F) unrestricted) → OPT_k(F^(m)) < ∞ in clause (c), and ε_m ∈ (0, 1]; reason: with OPT = ∞ the ε-large condition r*_i ≤ ε·OPT is vacuous (nondegeneracy); ε ∈ (0,1] is Definition 3's range
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Proposition 3, p. 12

import Mathlib
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_3a.hex_bb.Def_AnonPricingLarge_IsEpsLarge
import Definitions.hex_60.hex_ca.Def_AnonPricingLarge_orderStatCDF
import Definitions.hex_01.hex_45.Def_AnonPricingLarge_approxOrderStat

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Proposition 3 (higher order statistics from the first).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Proposition 3, p. 12:
"Given any `j ∈ [k]`, any parameter `δ ≤ 1/(4j)` and any price `p > 0`, if `F_i(p) ≥ 1 − δ` for all `i`, we have
`D_j(p) ∈ [(1 − δj) · D̂_j(p), (1 + 2δj) · D̂_j(p)]`. In a `ε`-large market, for any `p ≥ 1/k`, we have
`F_i(p) ≥ 1 − εk² log k`. In the limit where `ε → 0`, we have `D_j(p) = D̂_j(p)` for all `j ∈ [k]`."

(a) For every finite family of independent laws, every `j ≥ 1`, `0 ≤ δ ≤ 1/(4j)` and `p > 0` with `F_i(p) = Pr[v_i ≤ p] ≥ 1 − δ`
for all `i`: `(1 − δj)·D̂_j(p) ≤ D_j(p) ≤ (1 + 2δj)·D̂_j(p)`.

(c) For `k ≥ 1`, `j ∈ [k]`, `p ≥ 1/k`, and a sequence of quasi-regular instances `F^(m)` normalized by `AP_k(F^(m)) = 1`,
with finite optimal revenue, that are `ε_m`-large with `ε_m ∈ (0, 1]`, `ε_m → 0`: `D_j^(m)(p) − D̂_j^(m)(p) → 0`.

**Formalization Note.** In (a) the laws are arbitrary probability measures on `ℝ` (the proof uses only
independence and `F_i(p) ≥ 1 − δ`), and `j ∈ [k]` for an arbitrary `k` is `j ≥ 1`. "In the limit `ε → 0`" is read
as the sequence statement (c), under the Section 3 normalization `AP(F) = 1` (p. 7). The middle sentence (`F_i(p) ≥
1 − εk² log k`) is a typo for Corollary 2's `1 − ε·γk log k` and is covered by `corollary_2`, not restated here.
The parameter `δ` is taken non-negative: for `δ < 0` the hypothesis `F_i(p) ≥ 1 − δ > 1` is unsatisfiable when
`n ≥ 1`, and for `n = 0` (where `D_j = D̂_j = 1`) the printed lower bound `(1 − δj)·1 ≤ 1` fails. `OPT < ∞` in (c) excludes instances for which the `ε`-large condition `r*_i ≤ ε · OPT` is vacuous. -/
theorem proposition_3 :
    (∀ (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (δ p : ℝ),
      1 ≤ j → 0 ≤ δ → δ ≤ 1 / (4 * (j : ℝ)) → 0 < p →
      (∀ i, 1 - δ ≤ ((F i : Measure ℝ) (Set.Iic p)).toReal) →
      (1 - δ * j) * approxOrderStat F j p ≤ orderStatCDF F j p ∧
        orderStatCDF F j p ≤ (1 + 2 * δ * j) * approxOrderStat F j p) ∧
    (∀ (k j : ℕ) (p : ℝ) (N : ℕ → ℕ) (F : (m : ℕ) → Fin (N m) → ProbabilityMeasure ℝ) (ε : ℕ → ℝ),
      1 ≤ k → 1 ≤ j → j ≤ k → 1 / (k : ℝ) ≤ p →
      (∀ m, 0 < ε m ∧ ε m ≤ 1) → Tendsto ε atTop (𝓝 0) →
      (∀ m i, IsValueLaw (F m i : Measure ℝ)) →
      (∀ m i, QuerySampleRev.Supplement.IsQuasiRegular (F m i : Measure ℝ)) →
      (∀ m, AP k (F m) = 1) → (∀ m, OPT k (F m) < ⊤) →
      (∀ m, IsEpsLarge k (ε m) (F m)) →
      Tendsto (fun m => orderStatCDF (F m) j p - approxOrderStat (F m) j p) atTop (𝓝 0)) := by sorry

end AnonPricingLarge
