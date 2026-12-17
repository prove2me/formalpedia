-- Prove2me | Theorems.hex_bb.hex_65.Thm_AnonPricingLarge_proposition_2
-- name    : AnonPricingLarge.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:46.36049+00:00
-- url     : https://prove2.me/theorems/bb65c837-2187-577c-bc80-fdf5ba498002
-- title:
--   Proposition 2 — finite triangular reduction losing at most $\frac{1+\varepsilon kL}{(1-\varepsilon kL)^2}$ (corrected at $k=1$: $L\ge\mathrm{OPT}/\mathrm{AP}$ replaces $\gamma\log1=0$)
-- statement:
--   **Proposition 2.** Let $k\ge1$, $L\in\mathbb R$ and $\varepsilon\in(0,1]$ with $\varepsilon kL<1$. For every $\varepsilon$-large instance $F$ of quasi-regular value distributions with $0<\mathrm{AP}_k(F)$, $\mathrm{OPT}_k(F)<\infty$ and $\mathrm{OPT}_k(F)\le L\cdot\mathrm{AP}_k(F)$, there is a finite instance $\widehat F$ of triangular distributions that is $\varepsilon$-large, with $0<\mathrm{AP}_k(\widehat F)$, $\mathrm{OPT}_k(\widehat F)<\infty$ and
--   $$\frac{\mathrm{OPT}_k(F)}{\mathrm{AP}_k(F)}\cdot\frac{(1-\varepsilon kL)^2}{1+\varepsilon kL}\ \le\ \frac{\mathrm{OPT}_k(\widehat F)}{\mathrm{AP}_k(\widehat F)}.$$
--   With $L=\gamma\log k$ (Corollary 1, $k\ge2$) this is the printed statement: the ratio decreases by at most $\frac{1+\varepsilon\gamma k\log k}{(1-\varepsilon\gamma k\log k)^2}$ for $\varepsilon\in(0,\frac1{\gamma k\log k})$.
--
--   Differences from the source:
--   - generalization: γ log k (the Corollary 1 bound on OPT/AP) and ε ∈ (0, 1/(γk log k)) → any real L with OPT_k(F) ≤ L·AP_k(F), and ε·k·L < 1; reason: the proof (Lemmas 3–4, pp. 9–11) uses only r_i ≤ ε·OPT ≤ εL and q_i ≤ εkL under AP = 1; for k ≥ 2 L = γ log k is supplied by Corollary 1, which gives the printed statement
--   - correction: the case k = 1, where γ log 1 = 0, the printed range ε ∈ (0, 1/(γ·1·log 1)) divides by 0 and the printed factor is 1 → at k = 1 a bound OPT ≤ L·AP with εL < 1 is a hypothesis and the factor is (1 + εL)/(1 − εL)²; reason: no γ gives OPT ≤ γ log 1 · AP = 0, since OPT ≥ AP > 0; the proof (Lemmas 3–4, pp. 9–11) uses exactly this bound (q_i ≤ εγk log k, r_i ≤ εγ log k under AP = 1), so at k = 1 it proves nothing, and the hypothesis OPT ≤ L·AP is the one the proof uses; excluded cases: at k = 1, the instances with ε·OPT/AP ≥ 1 (no admissible L), and the printed factor 1 becomes (1 + εL)/(1 − εL)²; for k ≥ 2 none (L = γ log k gives the printed statement)
--   - encoding: ε ∈ (0, 1/(γk log k)) → ε ∈ (0, 1] and ε·k·L < 1; reason: Definition 3 restricts ε to (0, 1]
--   - reading: 'another instance F̂ with triangular distributions' (the proof uses N → ∞ auxiliary agents and infinitesimally small agents) → F̂ is a finite instance Fin m → triangular laws; reason: instances are finite families (Section 2); the limits are part of the proof, not the statement
--   - encoding: the ratio OPT(F)/AP(F) over every instance → only instances with 0 < AP(F) and OPT(F) < ∞ enter the ratio; reason: nondegeneracy: the ratio is undefined when AP(F) = 0 (all values 0) and is ∞/∞ when OPT(F) = ∞
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: monopoly revenue R_i(q*_i) = max_q q·v_i(q) (Definition 3) → QuerySampleRev.rStar (F_i) = sup_{p ≥ 0} p·Pr[v_i ≥ p]; reason: the maximum of the revenue curve equals the supremum of price revenues for a value law; the supremum also gives r* for Tri with q* = 0, whose maximum is not attained (footnote 2)
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Proposition 2, p. 8

import Mathlib
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_3a.hex_bb.Def_AnonPricingLarge_IsEpsLarge
import Definitions.hex_b4.hex_a2.Def_AnonPricingLarge_IsTriangular

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Proposition 2 (reduction to triangular instances).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Proposition 2, p. 8: "For any
`k ≥ 1`, `ε ∈ (0, 1/(γk log k))` and any instance `F` with quasi-regular distributions that satisfies the `ε`-large
market assumption, there exists another instance `F̂` with triangular distributions that also satisfies the
`ε`-large market assumption, and the approximation ratio of anonymous pricing decreases by at most
`(1 + ε·γk log k)/(1 − ε·γk log k)²`."

For `k ≥ 1`, any real `L`, `ε ∈ (0, 1]` with `ε·k·L < 1`, and any `ε`-large instance `F` of quasi-regular value
distributions with `0 < AP_k(F)`, `OPT_k(F) < ∞` and `OPT_k(F) ≤ L·AP_k(F)`, there is a finite instance `F̂` of
triangular distributions that is `ε`-large (same `ε`), with `0 < AP_k(F̂)`, `OPT_k(F̂) < ∞` and
`(OPT_k(F)/AP_k(F)) · (1 − εkL)²/(1 + εkL) ≤ OPT_k(F̂)/AP_k(F̂)`.

**Formalization Note.** The paper's `γ log k` (the Corollary 1 bound on `OPT/AP`) is replaced by any bound `L` on
this instance's `OPT/AP`; `L = γ log k` gives the printed statement for `k ≥ 2`, and at `k = 1` (where no `γ` satisfies
`OPT ≤ γ log 1 · AP = 0`) any `L ≥ OPT/AP` is used. The proof's `N → ∞` auxiliary agents do not enter the
statement: `F̂` is a finite instance. -/
theorem proposition_2 (k : ℕ) (hk : 1 ≤ k) (ε L : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεL : ε * k * L < 1)
    (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ)
    (hval : ∀ i, IsValueLaw (F i : Measure ℝ))
    (hqr : ∀ i, QuerySampleRev.Supplement.IsQuasiRegular (F i : Measure ℝ))
    (hlarge : IsEpsLarge k ε F) (hAP : 0 < AP k F) (hOPT : OPT k F < ⊤)
    (hgap : OPT k F ≤ ENNReal.ofReal L * AP k F) :
    ∃ (m : ℕ) (G : Fin m → ProbabilityMeasure ℝ),
      (∀ i, IsTriangular (G i : Measure ℝ)) ∧
      IsEpsLarge k ε G ∧ 0 < AP k G ∧ OPT k G < ⊤ ∧
      OPT k F / AP k F * ENNReal.ofReal ((1 - ε * k * L) ^ 2 / (1 + ε * k * L)) ≤
        OPT k G / AP k G := by sorry

end AnonPricingLarge
