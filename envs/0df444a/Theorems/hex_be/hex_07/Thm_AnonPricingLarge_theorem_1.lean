-- Prove2me | Theorems.hex_be.hex_07.Thm_AnonPricingLarge_theorem_1
-- name    : AnonPricingLarge.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:16:42.371688+00:00
-- url     : https://prove2.me/theorems/be078e4e-178f-52d0-b769-7f30b6e3f6e4
-- title:
--   Theorem 1 — anonymous pricing in large markets: $\rho(k)=2+O(1/\sqrt k)$, maximal at $k=1$ with $2.47\le\rho(1)<2.48$
-- statement:
--   **Theorem 1.** Let $\rho(k)$ be the worst-case ratio of the optimal revenue to the anonymous-pricing revenue over all finite instances of quasi-regular value distributions that are $\varepsilon$-large markets for $k$ units, in the limit $\varepsilon\to0$. Then there is a constant $C$ such that for every $k\ge1$, $\rho(k)$ is finite and
--   $$|\rho(k)-2|\ \le\ \frac{C}{\sqrt k};$$
--   moreover $\rho(k)\le\rho(1)$ for every $k\ge1$, and $2.47\le\rho(1)<2.48$.
--
--   Differences from the source:
--   - reading: max_F OPT(F)/AP(F) = 2 + O(1)/√k → ∃ C, ∀ k ≥ 1, ρ(k) < ∞ ∧ |ρ(k) − 2| ≤ C/√k; reason: O(1)/√k with one constant for all k ≥ 1 (k = 1 included); both directions of the absolute value
--   - reading: 'the worst case gap is maximized at 2.47 when k = 1' → ρ(k) ≤ ρ(1) for every k ≥ 1, and 2.47 ≤ ρ(1) < 2.48; reason: the printed 2.47 truncates the value ≈ 2.4762 of Equation (14)
--   - reading: the large market assumption 'in the limit of ε → 0' (pp. 6–7) → ρ(k) = inf over ε ∈ (0, 1] of the supremum of OPT/AP over ε-large instances; reason: an ε-large market is ε'-large for ε' ≥ ε, so the supremum is non-decreasing in ε and its limit as ε → 0⁺ is the infimum
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: the ratio OPT(F)/AP(F) over every instance → only instances with 0 < AP(F) and OPT(F) < ∞ enter the ratio; reason: nondegeneracy: the ratio is undefined when AP(F) = 0 (all values 0) and is ∞/∞ when OPT(F) = ∞
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: monopoly revenue R_i(q*_i) = max_q q·v_i(q) (Definition 3) → QuerySampleRev.rStar (F_i) = sup_{p ≥ 0} p·Pr[v_i ≥ p]; reason: the maximum of the revenue curve equals the supremum of price revenues for a value law; the supremum also gives r* for Tri with q* = 0, whose maximum is not attained (footnote 2)
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Theorem 1, p. 6

import Mathlib
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Theorem 1 (anonymous pricing in large markets: `2 + O(1/√k)`, maximal at `k = 1`).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1,
Theorem 1, p. 6: "For quasi-regular distributions that satisfy the large market assumption, the worst-case
approximation ratio of anonymous pricing to the optimal revenue is `max_F OPT(F)/AP(F) = 2 + O(1)/√k`.
Moreover, the worst case gap is maximized at 2.47 when `k = 1`."

With `ρ(k)` (`rho k`) the `ε → 0` limit of the worst-case `OPT/AP` over quasi-regular `ε`-large `k`-unit
instances: there is one constant `C` with `ρ(k)` finite and `|ρ(k) − 2| ≤ C/√k` for every `k ≥ 1`; `ρ(k) ≤ ρ(1)` for
every `k ≥ 1`; and `2.47 ≤ ρ(1) < 2.48`.

**Formalization Note.** `2 + O(1)/√k` is read as `∃ C, ∀ k ≥ 1, |ρ(k) − 2| ≤ C/√k` with `C` chosen before `k`;
both directions of the absolute value are asserted, and `k = 1` is included. "Maximized at 2.47" is read as
`ρ(k) ≤ ρ(1)` together with `ρ(1) ∈ [2.47, 2.48)` (the paper's value is `≈ 2.4762`, Equation (14)). The ratio and
`ρ` live in `[0, ∞]`; finiteness of `ρ(k)` is part of the conclusion, so `toReal` is exact. -/
theorem theorem_1 :
    ∃ C : ℝ,
      (∀ k : ℕ, 1 ≤ k → rho k ≠ ⊤ ∧ |(rho k).toReal - 2| ≤ C / Real.sqrt k) ∧
      (∀ k : ℕ, 1 ≤ k → rho k ≤ rho 1) ∧
      ENNReal.ofReal 2.47 ≤ rho 1 ∧ rho 1 < ENNReal.ofReal 2.48 := by sorry

end AnonPricingLarge
