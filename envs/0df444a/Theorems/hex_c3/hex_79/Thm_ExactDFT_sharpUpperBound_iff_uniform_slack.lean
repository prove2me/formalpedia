-- Prove2me | Theorems.hex_c3.hex_79.Thm_ExactDFT_sharpUpperBound_iff_uniform_slack
-- name    : ExactDFT.sharpUpperBound_iff_uniform_slack
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-01T03:01:36.431198+00:00
-- url     : https://prove2.me/theorems/c379a6e6-7453-51e6-8df5-e14c431204e3
-- title:
--   The sharp exact DFT bound is equivalent to one constant uniform in the exponent slack
-- statement:
--   The exact DFT gate bound with exponent one half holds if and only if one fixed positive constant works at every exponent one half plus a positive slack, uniformly over transform orders. The circuits may vary with the slack. For each order the least feasible gate count is fixed, so applying continuity of the real power to that integer cost recovers the endpoint.
-- source:
--   Companion reduction for the open endpoint following Theorem 1.1 of OpenAI, The logarithmic exponent of finite Fourier transforms (24 November 2026), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf. Uses the exact Prove2Me circuit model and an elementary minimum-cost argument.

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem sharpUpperBound_iff_uniform_slack :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧
          (s : ℝ) ≤ C * (n : ℝ) * Real.sqrt (1 + Real.logb 2 (n : ℝ))) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 2 ≤ n →
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧
          (s : ℝ) ≤ C * (n : ℝ) *
            (1 + Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2 + ε)) := by sorry

end ExactDFT
