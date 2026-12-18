-- Prove2me | Theorems.hex_79.hex_8f.Thm_OneGateComplexity_proposition_9
-- name    : OneGateComplexity.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:41.763192+00:00
-- url     : https://prove2.me/theorems/798f4d1a-8c3d-5cbb-bd7d-60480e0bfade
-- title:
--   Proposition 9 — short-time linear complexity bound $\mathbb P[C_{1/2}(U_T)\le cT]\le e^{-\Omega(T)}$ for $2\le T\le c_0n$
-- statement:
--   There exist absolute constants $c_0,c,a>0$ such that for all $n$ and all $2\le T\le c_0n$,
--   $$\mathbb P\big[C_{1/2}(U_T)\le cT\big]\le\exp(-aT).$$
--
--   Differences from the source:
--   - reading: the constant c of 'P[C_{1/2}(U_T) ≤ cT]' is not introduced → c is an absolute constant, existentially quantified together with c₀; reason: the proof shows every 1/2-approximation needs at least pT/8 gates with probability 1 − e^{−Ω(T)} (p. 20), so any c < p/8 works
--   - reading: exp(−Ω(T)) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - encoding: C_ε(U) ≤ x → (complexity ε U : ℝ≥0∞) ≤ ENNReal.ofReal x with complexity ε U ∈ ℕ∞ the least r such that some product of r two-qubit gates is within operator norm ε (⊤ if none); reason: the least number of gates is attained; for x ≥ 0 the events coincide
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Proposition 9, p. 20

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Proposition 9 (arXiv:2609.17457v1, p. 20). There exist absolute constants `c₀, c, a > 0` such
that for all `n` and `2 ≤ T ≤ c₀n`, `P[C_{1/2}(U_T) ≤ cT] ≤ exp(−aT)`. -/
theorem proposition_9 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T → (T : ℝ) ≤ c₀ * n →
      (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c * T)} ≤
        Real.exp (-(a * T)) := by sorry

end OneGateComplexity
