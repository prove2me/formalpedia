-- Prove2me | Theorems.hex_6d.hex_9a.Thm_MixedTomoReduction_proposition_1_4
-- name    : MixedTomoReduction.proposition_1_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:22.47931+00:00
-- url     : https://prove2.me/theorems/6d9a2dd5-b3f5-5eb6-a517-c864c6b3c5ce
-- title:
--   Hayashi's algorithm succeeds with probability $1-\delta$
-- statement:
--   There is an absolute constant $C>0$ such that for every $d\ge1$, $\varepsilon,\delta\in(0,1)$, every $n\ge C\cdot\frac{d+\log(1/\delta)}{\varepsilon}$ and every pure state $|\psi\rangle\in\mathbb C^d$: if Hayashi's measurement $\{d[n]|u\rangle\langle u|^{\otimes n}du\}$ is performed on $|\psi\rangle^{\otimes n}$ with outcome $|v\rangle$, then
--   $$\Pr\big[|\langle v|\psi\rangle|^2\ge1-\varepsilon\big]\ge1-\delta .$$
--
--   This is the optimal dependence on the failure probability for Hayashi's estimator, and through the reduction gives a sample-optimal (not gate-efficient) mixed state algorithm.
--
--   Differences from the source:
--   - reading: n = O((d + log(1/δ))/ε) → there is an absolute C > 0 such that the conclusion holds for every n ≥ C·(d + log(1/δ))/ε, for all d ≥ 1 and ε, δ ∈ (0,1); reason: the standard meaning of the O(·) sample bound; C may not depend on d, r, ε, δ and the proofs are monotone in n
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 6, Proposition 1.4 (restated as Proposition 5.1, proof p. 30)

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 1.4 (p. 6): Hayashi's algorithm succeeds with probability `1 − δ` from
`n = O((d + log(1/δ))/ε)` copies.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_1_4 :
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 1 ≤ d → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ n : ℕ, C * ((d : ℝ) + Real.log (1 / δ)) / ε ≤ n →
        ∀ ψ : Fin d → ℂ, IsUnitVec ψ →
          hayashiLaw n (tensorPower n (pure ψ)) {v | ‖braket v ψ‖ ^ 2 < 1 - ε} ≤
            ENNReal.ofReal δ := by sorry

end MixedTomoReduction
