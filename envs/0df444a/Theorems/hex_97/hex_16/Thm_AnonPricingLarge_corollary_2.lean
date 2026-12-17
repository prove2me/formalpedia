-- Prove2me | Theorems.hex_97.hex_16.Thm_AnonPricingLarge_corollary_2
-- name    : AnonPricingLarge.corollary_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:39.223468+00:00
-- url     : https://prove2.me/theorems/97161b38-80ac-5082-8757-15c1982c211d
-- title:
--   Corollary 2 — $F_i(p)\ge1-\varepsilon kL$ for $p\ge1/k$ when $\mathrm{AP}=1$, $\mathrm{OPT}\le L$ (corrected: $\gamma\log k$ replaced by a bound $L$ on $\mathrm{OPT}$; false at $k=1$ as printed)
-- statement:
--   **Corollary 2.** Let $k\ge1$, $\varepsilon\in(0,1]$ and $L\in\mathbb R$. For every $\varepsilon$-large instance of quasi-regular value distributions with $\mathrm{AP}_k(F)=1$ and $\mathrm{OPT}_k(F)\le L$, every price $p\ge\frac1k$ and every agent $i$:
--   $$F_i(p)=\Pr[v_i\le p]\ \ge\ 1-\varepsilon\cdot kL.$$
--   With $L=\gamma\log k$, the bound that Corollary 1 supplies for $k\ge2$, this is the printed $F_i(p)\ge1-\varepsilon\cdot\gamma k\log k$.
--
--   Differences from the source:
--   - generalization: γ log k, with γ 'the constant in Corollary 1' bounding OPT/AP → any real L with OPT_k(F) ≤ L for the instance at hand (AP = 1); reason: the proof (p. 21) uses only OPT ≤ γ log k under AP = 1; for k ≥ 2 Corollary 1 supplies L = γ log k, so the printed statement is the special case
--   - correction: the printed claim at k = 1: F_i(p) ≥ 1 − ε·γ·1·log 1 = 1 for every p ≥ 1 → F_i(p) ≥ 1 − ε·L with OPT ≤ L; at k = 1 no L ≤ γ log 1 = 0 exists because OPT ≥ AP = 1; reason: counterexample (DISPROOF.md): k = 1, ε = 1, one agent Tri_{1,1/2}: AP = OPT = 1, the market is 1-large, but F_1(1) = 1/3 < 1; the bound hypothesis repairs this; excluded cases: none (every instance satisfies OPT ≤ L for L = OPT)
--   - reading: the Section 3 normalization 'the optimal revenue from anonymous pricing equals one' (p. 7) → hypothesis AP_k(F) = 1; reason: the standing normalization under which the corollary is stated
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: monopoly revenue R_i(q*_i) = max_q q·v_i(q) (Definition 3) → QuerySampleRev.rStar (F_i) = sup_{p ≥ 0} p·Pr[v_i ≥ p]; reason: the maximum of the revenue curve equals the supremum of price revenues for a value law; the supremum also gives r* for Tri with q* = 0, whose maximum is not attained (footnote 2)
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Corollary 2, p. 7

import Mathlib
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_3a.hex_bb.Def_AnonPricingLarge_IsEpsLarge

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Corollary 2 (agents' values are dispersed in large markets).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Corollary 2, p. 7: "For
any `p ≥ 1/k`, in `ε`-large markets with quasi-regular distributions, we have `F_i(p) ≥ 1 − ε · γk log k`", under the
normalization "the optimal revenue from anonymous pricing equals one" and "Let `γ` be the constant in Corollary 1
such that the worst case gap … is at most `γ · log k`" (p. 7).

For `k ≥ 1`, `ε ∈ (0, 1]`, any real `L`, and any `ε`-large instance of quasi-regular value distributions with
`AP_k(F) = 1` and `OPT_k(F) ≤ L`: for every price `p ≥ 1/k` and every agent `i`, `F_i(p) = Pr[v_i ≤ p] ≥ 1 − ε·k·L`.

**Formalization Note.** The paper's `γ log k` (an upper bound on `OPT` under `AP = 1`) is replaced by an arbitrary
bound `L` on `OPT(F)`; with `L = γ log k` this is the printed statement for `k ≥ 2`, where Corollary 1 supplies the
bound. At `k = 1`, `γ log 1 = 0` bounds no instance (`OPT ≥ AP = 1`) and the printed bound `F_i(p) ≥ 1` is false; the
hypothesis `OPT ≤ L` repairs that case. -/
theorem corollary_2 (k : ℕ) (hk : 1 ≤ k) (ε L : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ)
    (hval : ∀ i, IsValueLaw (F i : Measure ℝ))
    (hqr : ∀ i, QuerySampleRev.Supplement.IsQuasiRegular (F i : Measure ℝ))
    (hlarge : IsEpsLarge k ε F) (hAP : AP k F = 1) (hOPT : OPT k F ≤ ENNReal.ofReal L)
    (p : ℝ) (hp : 1 / (k : ℝ) ≤ p) (i : Fin n) :
    1 - ε * k * L ≤ ((F i : Measure ℝ) (Set.Iic p)).toReal := by sorry

end AnonPricingLarge
