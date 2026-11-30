-- Prove2me | Theorems.hex_6b.hex_24.Thm_AlmostLinearModComp_Composition_U_cost_shape
-- name    : AlmostLinearModComp.Composition.U.cost_shape
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:18:08.697212+00:00
-- url     : https://prove2.me/theorems/6b24e59a-a363-5c14-a275-0be33e00d571
-- title:
--   Polylogarithmic factors are absorbed by $2^{O(\sqrt{\log n})}$
-- statement:
--   This is the asymptotic absorption step at the end of the cost analysis of Theorem 1.1 (Zhou–Wang): the explicit gate bound of the almost-linear modular-composition circuit, which carries polylogarithmic factors, is of the form $n\cdot 2^{O(\sqrt{\log n})}$.
--
--   Write $\ell=\log_2 n$. There are absolute constants $C_0,C_1>0$ such that for every integer $n\ge 2$,
--
--   $$
--   85\,532\,516\; n\,\sqrt{\ell+3}\,(\ell+3)^5\,\bigl(\log_2(\ell+3)+3\bigr)^2\,2^{2\sqrt2\sqrt{\ell}}\;\le\; C_0\, n\, 2^{C_1\sqrt{\log_2 n}}.
--   $$
--
--   The left-hand side is the explicit gate count proved for the optimized circuit (the constant $85\,532\,516$ comes from the authors' formal cost accounting); the inequality shows that all polylogarithmic factors are swallowed by the factor $2^{O(\sqrt{\log n})}$, which yields the cost clause of Theorem 1.1.
--
--   **Formalization Note** Logarithms are written as `Real.log n / Real.log 2` on the left and `Real.logb 2 n` on the right; the power $2^{C_1\sqrt{\cdot}}$ is `Real.rpow`.
-- source:
--   Zhou--Wang, STOC 2027 submission #450, Theorem 1.1 (printed p.1) and the cost analysis concluding the proof (printed p.8); explicit constant from the authors' Lean development (almost-linear-modular-composition-lean, OptimizedLogCost.lean, universalOptimizedModularCompositionCircuit_cost_log_real)

import Mathlib

namespace AlmostLinearModComp.Composition.U
theorem cost_shape : ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ n : ℕ, 2 ≤ n →
    (85_532_516 : ℝ) * (n : ℝ) *
          Real.sqrt (Real.log (n : ℝ) / Real.log 2 + 3) *
          (Real.log (n : ℝ) / Real.log 2 + 3) ^ 5 *
          (Real.log (Real.log (n : ℝ) / Real.log 2 + 3) / Real.log 2 + 3) ^ 2 *
          (2 : ℝ) ^ (2 * Real.sqrt 2 *
            Real.sqrt (Real.log (n : ℝ) / Real.log 2)) ≤
      C₀ * n * Real.rpow 2 (C₁ * Real.sqrt (Real.logb 2 n)) := by sorry
end AlmostLinearModComp.Composition.U
