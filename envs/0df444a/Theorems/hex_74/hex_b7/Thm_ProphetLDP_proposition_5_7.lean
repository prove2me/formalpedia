-- Prove2me | Theorems.hex_74.hex_b7.Thm_ProphetLDP_proposition_5_7
-- name    : ProphetLDP.proposition_5_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:51.872278+00:00
-- url     : https://prove2.me/theorems/74b7f530-439c-59ea-9d8a-a9a5654ca728
-- title:
--   Proposition 5.7 — threshold rule with time-varying randomized response earns e^ε/(n−1+e^ε)·E[X_τ(T)] (corrected: median clause needs P(max_i X_i ≥ T) = 1/2)
-- statement:
--   Let $n\ge1$, $\varepsilon\ge0$, $X\in\mathcal C_n$ and $T\ge0$. Let $Q_n=1$ and $Q_i(\cdot\mid x)=\mathrm{Ber}\big(\frac{e^\varepsilon}{n-i+e^\varepsilon}\mathbf 1[x\ge T]+\frac1{n-i+e^\varepsilon}\mathbf 1[x<T]\big)$ for $i\le n-1$, $\tau_\varepsilon=\min\{i:Z_i=1\}$, $\tau(T)=\min\{i:X_i\ge T\}$, and $c=\frac{e^\varepsilon}{n-1+e^\varepsilon}$. Then:
--   1. every $Q_i$ is $\varepsilon$-LDP and $\mathbb E[X_{\tau_\varepsilon}]\ge c\,\mathbb E[X_{\tau(T)}]$;
--   2. if $\tau(T)$ achieves a $1/2$ competitive ratio, $\mathbb E[X_{\tau(T)}]\ge\frac12\mathbb E[\max_iX_i]$, then $\mathbb E[X_{\tau_\varepsilon}]\ge c\cdot\frac12\,\mathbb E[\max_iX_i]$;
--   3. if $P(\max_iX_i\ge T)=\frac12$ (then $T$ is a median of $\max_iX_i$; every median at which $\max_iX_i$ has no atom qualifies), then $\mathbb E[X_{\tau(T)}]\ge\frac12\mathbb E[\max_iX_i]$ and $\mathbb E[X_{\tau_\varepsilon}]\ge c\cdot\frac12\,\mathbb E[\max_iX_i]$.
--
--   Differences from the source:
--   - correction: T = median(max_i X_i) gives E[X_{τ(T)}] ≥ ½ E[max_i X_i] → clause 3 requires of the median T that P(max_i X_i ≥ T) = ½; reason: false when P(max_i X_i ≥ T) > ½: n = 2, X_1 = 1 a.s., X_2 = B w.p. δ < ½ else 0 has median 1 with P(max ≥ 1) = 1, τ(T) stops at X_1 (E[X_{τ(T)}] = 1) while E[max] = 1 + δ(B − 1) → ∞ (DISPROOF.md); with P(max ≥ T) = ½ Samuel-Cahn's argument applies. Excluded cases: medians with P(max_i X_i ≥ T) > ½, which needs an atom of max_i X_i at T (clauses 1 and 2 still cover every T)
--   - encoding: T = median(...) (or any single threshold rule that achieves a 1/2 competitive ratio); E[X_{τ_ε}] ≥ c E[X_{τ(T)}] ≥ c ½ E[max] → three clauses: (1) every T ≥ 0: Q_i ∈ Q_ε and the first inequality; (2) every T with 2⁻¹ M ≤ E[X_{τ(T)}]: the bound c·½·M; (3) the median clause; reason: the first inequality never uses the choice of T (proof, p. 14); the parenthetical is the hypothesis of clause 2
--   - encoding: Q_n = 1; Q_i for i ≤ n−1 with denominators n − i + e^ε → thresholdMech ε n T, 0-based: constant report true at position n − 1, denominators n − (i+1) + e^ε; reason: index shift only
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 5.7, p. 14

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq
import Definitions.hex_0e.hex_40.Def_ProphetLDP_thresholdMech

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 5.7** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 5.7, p. 14, PDF 15), with the median clause
corrected.

"Let `T = median(max_{i∈[n]} X_i)` (or any single threshold rule that achieves a 1/2 competitive ratio) and
consider the sequence of mechanisms `Q_i` defined as, `Q_n = 1`, and for `i ≤ n − 1` and `x ≥ 0`,
`Q_i(· | x) = Ber(e^ε/(n−i+e^ε) 1[x ≥ T] + 1/(n−i+e^ε) 1[x < T])`. Let `τ_ε = min{i ∈ [n] : Z_i = 1}` where
`Z_i ∼ Q_i(·|x)`. Then, `Q_i ∈ Q_ε` and
`E[X_{τ_ε}] ≥ e^ε/(n−1+e^ε) · E[X_{τ(T)}] ≥ e^ε/(n−1+e^ε) · 1/2 · E[max_{i∈[n]} X_i]`."

**Formalization Note.**
* Clause (i), for every threshold `T ≥ 0`: every `Q_i` is `ε`-LDP and
  `E[X_{τ_ε}] ≥ c · E[X_{τ(T)}]`, `c = e^ε/(n−1+e^ε)` (the proof never uses the median).
* Clause (ii), "any single threshold rule that achieves a 1/2 competitive ratio": if
  `E[X_{τ(T)}] ≥ ½ E[max_i X_i]` then `E[X_{τ_ε}] ≥ c · ½ · E[max_i X_i]`.
* Clause (iii), the median: **corrected**. With `T` a median of `max_i X_i` the printed claim
  `E[X_{τ(T)}] ≥ ½ E[max_i X_i]` is false when `max_i X_i` has an atom at `T` (`n = 2`, `X_1 = 1`,
  `X_2 = B` w.p. `δ < ½` else `0`: the median is `1`, `τ(T)` stops at `X_1 = 1`, `E[max] = 1 + δ(B − 1)`).
  The clause is stated for a median `T` with `P(max_i X_i ≥ T) = ½` exactly (such a `T` is a median,
  since then `P(max_i X_i ≤ T) ≥ P(max_i X_i < T) = ½`; every median at which `max_i X_i` has no atom
  qualifies). The counterexample has `P(max_i X_i ≥ T) = 1 > ½`; with equality Samuel-Cahn's argument
  applies: `E[X_{τ(T)}] ≥ T/2 + E[(max_i X_i − T)^+]/2 ≥ E[max_i X_i]/2`. It gives both inequalities
  of the chain.
* `τ(T)` is `thresholdRule T` on the values, `τ_ε` is `firstTrue` on the reports; `Q_i` is
  `thresholdMech ε n T` (0-based, `Def_ProphetLDP_thresholdMech`). Expectations in `[0, ∞]`.
  `n ∈ N*`, `ε ≥ 0`, `X ∈ C_n` (§3). -/
theorem proposition_5_7 (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) (T : ℝ≥0) :
    let Q : Fin n → Kernel ℝ≥0 Bool := thresholdMech ε n T
    let τε : (Fin n → ℝ≥0 × Bool) → WithTop (Fin n) := firstTrue (fun i ω => (ω i).2)
    let EτT : ℝ≥0∞ := ∫⁻ ω, stopped (fun i ω => ω i) (thresholdRule T) ω ∂(Measure.pi F)
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε))
    let maxX : (Fin n → ℝ≥0) → ℝ≥0∞ := fun ω => ⨆ i, ((ω i : ℝ≥0) : ℝ≥0∞)
    ((∀ i, IsLDP ε (Q i)) ∧ c * EτT ≤ stopValue F Q τε) ∧
      (2⁻¹ * M F ≤ EτT → c * (2⁻¹ * M F) ≤ stopValue F Q τε) ∧
      ((Measure.pi F) {ω | (T : ℝ≥0∞) ≤ maxX ω} = 2⁻¹ →
        2⁻¹ * M F ≤ EτT ∧ c * (2⁻¹ * M F) ≤ stopValue F Q τε) := by sorry

end ProphetLDP
