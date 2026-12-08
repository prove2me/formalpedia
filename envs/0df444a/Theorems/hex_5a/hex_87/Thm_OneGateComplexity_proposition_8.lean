-- Prove2me | Theorems.hex_5a.hex_87.Thm_OneGateComplexity_proposition_8
-- name    : OneGateComplexity.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:44.568475+00:00
-- url     : https://prove2.me/theorems/5a87a8b7-c5fb-5e87-9170-bc2769140f1c
-- title:
--   Proposition 8 — large-time complexity bound $\mathbb P[C_{1/2}(U_T)\le cT/\log T]\le e^{-\Omega((T/n^2)(1+\log(D/T)))}$
-- statement:
--   Take $\epsilon=1/2$.
--
--   1. (5.1) For every $c_0>0$ there are constants $c,a>0$, depending only on $c_0$, such that for all $n$ and all $\max\{2,c_0n\}\le T\le D$,
--   $$\mathbb P\Big[C_\epsilon(U_T)\le c\frac T{\log T}\Big]\le\exp\Big(-a\frac T{n^2}\Big(1+\log\frac DT\Big)\Big).$$
--   2. Furthermore, for every $c_0>0$ and $C_1>0$ there are $c',a'>0$ such that for all $n$ and $\max\{2,c_0n\}\le T\le D$ with $T\le C_1n^2$, $\mathbb P[C_\epsilon(U_T)\le c'T/\log T]\le\exp(-a'T)$.
--
--   Differences from the source:
--   - reading: 'There exist constants c, C > 0, depending only on c₀' while C does not occur in (5.1) → ∃ c > 0 and the Ω constant a > 0, depending only on c₀; reason: C is the proof's prefactor, absorbed into Ω (pp. 19–20)
--   - reading: exp(−Ω((T/n²)(1 + log(D/T)))) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - reading: 'Furthermore, for T = O(n²) the r.h.s. can be improved to exp(−Ω(T))' → for every C₁ > 0 there are constants (depending on C₁) such that for T ≤ C₁n² the bound exp(−a′T) holds; reason: the proof's ℓ = min{T, d} = Θ(T) holds for every fixed C₁ (pp. 18–20, 'a smaller c if necessary'); this implies the literal reading for any one constant
--   - encoding: max{2, c₀n} ≤ T ≤ D → 2 ≤ T, c₀n ≤ T, T ≤ D; reason: same range
--   - encoding: C_ε(U) ≤ x → (complexity ε U : ℝ≥0∞) ≤ ENNReal.ofReal x with complexity ε U ∈ ℕ∞ the least r such that some product of r two-qubit gates is within operator norm ε (⊤ if none); reason: the least number of gates is attained; for x ≥ 0 the events coincide
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Proposition 8, p. 19

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Proposition 8 (arXiv:2609.17457v1, p. 19), `ε = 1/2`. For every `c₀ > 0` there are constants
`c, a > 0` depending only on `c₀` such that for all `n` and `max{2, c₀n} ≤ T ≤ D`,
`P[C_ε(U_T) ≤ cT/log T] ≤ exp(−a (T/n²)(1 + log(D/T)))` (5.1).
Furthermore, for every `c₀ > 0` and `C₁ > 0` there are `c', a' > 0` such that if moreover
`T ≤ C₁ n²`, `P[C_ε(U_T) ≤ c'T/log T] ≤ exp(−a'T)`. -/
theorem proposition_8 :
    (∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T → c₀ * n ≤ T →
      T ≤ Ddim n →
        (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c * T / Real.log T)} ≤
          Real.exp (-(a * ((T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T)))))) ∧
    (∀ c₀ : ℝ, 0 < c₀ → ∀ C₁ : ℝ, 0 < C₁ → ∃ c' : ℝ, 0 < c' ∧ ∃ a' : ℝ, 0 < a' ∧
      ∀ n T : ℕ, 2 ≤ T → c₀ * n ≤ T → T ≤ Ddim n → (T : ℝ) ≤ C₁ * (n : ℝ) ^ 2 →
        (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c' * T / Real.log T)} ≤
          Real.exp (-(a' * T))) := by sorry

end OneGateComplexity
