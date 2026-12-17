-- Prove2me | Theorems.hex_a3.hex_f1.Thm_ProphetLDP_proposition_6_2
-- name    : ProphetLDP.proposition_6_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:16.903464+00:00
-- url     : https://prove2.me/theorems/a3f147c7-ed97-560d-934a-eea2a36d3949
-- title:
--   Proposition 6.2 — under Assumption 1, optimal private-prophet mechanisms exist with at most |X| outputs and staircase form
-- statement:
--   Under Assumption 1 (as in Lemma 6.1, alphabet $S$) and $\varepsilon\ge0$, there are discrete $\varepsilon$-LDP mechanisms $Q^*_1,\dots,Q^*_n$ that maximize $L$ over $(\mathcal Q^{disc}_\varepsilon)^n$, such that for every $i$: (1) at most $|S|$ outputs $z$ have $Q^*_i(z\mid v)\neq0$ for some $v\in S$; (2) $Q^*_i$ is a staircase mechanism: for every such $z$ and all $x,x'\in S$, $\big|\log\frac{Q^*_i(z\mid x)}{Q^*_i(z\mid x')}\big|\in\{0,\varepsilon\}$, i.e. $Q^*_i(z\mid x)=Q^*_i(z\mid x')$ or one equals $e^\varepsilon$ times the other.
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: Assumption 1 alphabet X, Q_ε^disc → as in Lemma 6.1: Finset S, IsLDP ε kernels into ℕ; reason: see Lemma 6.1
--   - encoding: Q* maximize L(Q_1, …, Q_n) (over Q_ε^disc) → L F Q = Ldisc ε F (the supremum over discrete ε-LDP mechanisms); reason: maximizing means attaining the supremum; existence is part of the claim
--   - encoding: |Range(Q_i)| smaller than |X|; |log(Q_i(z|x)/Q_i(z|x′))| ∈ {0, ε} → encard {z | ∃ v ∈ S, Q i v {z} ≠ 0} ≤ |S|; Q(z|x) = Q(z|x′) ∨ Q(z|x) = e^ε Q(z|x′) ∨ Q(z|x′) = e^ε Q(z|x) for z in the range; reason: 'smaller than' read as ≤; on the range all probabilities are positive (ε-LDP), so the log-ratio condition is this multiplicative one
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 6.2, p. 16

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_2e.hex_86.Def_ProphetLDP_L

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 6.2** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 6.2, p. 16, PDF 17).

"For `ε ≥ 0`, there exists LDP mechanisms `Q*_i` which maximize `L(Q_1, …, Q_n)` where (1) For all `i ∈ [n]`, the
alphabet size `|Range(Q_i)|` can always be taken smaller than `|X|` the original data alphabet size, with no loss
of utility. (2) The prophet can always only use staircase mechanisms with no loss of utility, that is to say,
for `i ∈ [n]` mechanisms `Q_i ∈ Q_ε^disc` which satisfy the following constraint:
`|log(Q_i(z | x)/Q_i(z | x′))| ∈ {0, ε}`, for all `x, x′ ∈ X` and `z ∈ Range(Q_i)`."

**Formalization Note.**
* Setting of §6.1: Assumption 1 with data alphabet `S` (as in Lemma 6.1) and discrete mechanisms
  (`Kernel ℝ≥0 ℕ`). "Maximize" is over `Q_ε^disc`: `L F Q = Ldisc ε F`, the supremum, so existence of
  an optimum is part of the claim. One family `Q*` satisfies (1) and (2) together.
* (1): the outputs `z` with `Q_i({z} | v) ≠ 0` for some `v ∈ S` (the range) number at most `|S|`
  (`Set.encard`, so an infinite range fails it).
* (2): `|log(Q_i(z|x)/Q_i(z|x'))| ∈ {0, ε}` (the rendered PDF prints the absolute value; the text layer
  drops the bars) is stated without logarithms: for every `z` in the range and `x, x′ ∈ S`,
  `Q_i(z|x) = Q_i(z|x')`, or one is `e^ε` times the other. On the range every `Q_i(z|x)` is positive
  (`ε`-LDP with finite `ε`), so the ratio and its logarithm are defined. -/
theorem proposition_6_2 (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) (S : Finset ℝ≥0) (hS : ∀ j, F j (↑S)ᶜ = 0)
    (hSatom : ∀ v ∈ S, ∃ j, F j {v} ≠ 0) :
    ∃ Q : Fin n → Kernel ℝ≥0 ℕ, (∀ i, IsLDP ε (Q i)) ∧ L F Q = Ldisc ε F ∧
      (∀ i, {z : ℕ | ∃ v ∈ S, Q i v {z} ≠ 0}.encard ≤ (S.card : ℕ∞)) ∧
      (∀ i (z : ℕ), (∃ v ∈ S, Q i v {z} ≠ 0) → ∀ x ∈ S, ∀ x' ∈ S,
        Q i x {z} = Q i x' {z} ∨ Q i x {z} = ENNReal.ofReal (Real.exp ε) * Q i x' {z} ∨
          Q i x' {z} = ENNReal.ofReal (Real.exp ε) * Q i x {z}) := by sorry

end ProphetLDP
