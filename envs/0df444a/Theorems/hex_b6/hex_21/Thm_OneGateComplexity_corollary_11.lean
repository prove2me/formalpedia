-- Prove2me | Theorems.hex_b6.hex_21.Thm_OneGateComplexity_corollary_11
-- name    : OneGateComplexity.corollary_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:41.681624+00:00
-- url     : https://prove2.me/theorems/b62189d9-8964-5080-b801-09b036bdf482
-- title:
--   Corollary 11 — all-to-all circuits: (A.1) and (A.2) with $L_T=\min\{T/n,D\}$
-- statement:
--   For all-to-all 2-local random quantum circuits with $T$ gates and $L_T=\min\{T/n,D\}$, there exist absolute constants $c,a>0$ such that for all $n$ and all $T\ge1$,
--   $$\sup_{V\in U(N)}\mathbb P[d_2(U_T,V)\le1]\le\exp(-aL_T),\qquad\mathbb P\Big[C_{1/2}(U_T)\le\frac{cL_T}{\log n+\log(1+L_T)}\Big]\le\exp(-aL_T).$$
--
--   Differences from the source:
--   - reading: exp(−Ω(L_T)) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - encoding: sup_V P[…] ≤ X → ∀ V, P[…] ≤ X; reason: a supremum is bounded by X iff every term is
--   - encoding: C_ε(U) ≤ x → (complexity ε U : ℝ≥0∞) ≤ ENNReal.ofReal x with complexity ε U ∈ ℕ∞ the least r such that some product of r two-qubit gates is within operator norm ε (⊤ if none); reason: the least number of gates is attained; for x ≥ 0 the events coincide
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Corollary 11, p. 22

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Corollary 11 (arXiv:2609.17457v1, p. 22). For all-to-all 2-local random quantum circuits with
`T` gates and `L_T = min{T/n, D}`, there exist absolute constants `c, a > 0` such that for all `n`
and `T ≥ 1`, `sup_{V ∈ U(N)} P[d₂(U_T, V) ≤ 1] ≤ exp(−a L_T)` and
`P[C_{1/2}(U_T) ≤ c L_T/(log n + log(1 + L_T))] ≤ exp(−a L_T)`. -/
theorem corollary_11 :
    ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 1 ≤ T →
      (∀ V : UN n,
        (circuitLaw n T).real {ω | d2 (circuitU ω) (V : Mat n) ≤ 1} ≤
          Real.exp (-(a * min ((T : ℝ) / n) (Ddim n : ℝ)))) ∧
      (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤
            ENNReal.ofReal (c * min ((T : ℝ) / n) (Ddim n : ℝ) /
              (Real.log n + Real.log (1 + min ((T : ℝ) / n) (Ddim n : ℝ))))} ≤
        Real.exp (-(a * min ((T : ℝ) / n) (Ddim n : ℝ))) := by sorry

end OneGateComplexity
