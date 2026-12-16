-- Prove2me | Theorems.hex_7f.hex_26.Thm_QuantumMoment_hamburger_moment_problem
-- name    : QuantumMoment.hamburger_moment_problem
-- status  : Open
-- author  : @LG
-- created : 2026-12-16T18:05:11.796586+00:00
-- url     : https://prove2.me/theorems/7f26629c-6b98-5b75-b45b-791331ae1fc9
-- title:
--   Classical Hamburger moment problem (proved)
-- statement:
--   The classical Hamburger moment problem (Hamburger 1920-21): a real sequence is the moment sequence of a positive Borel measure on R if and only if all its Hankel matrices (m_{i+j}) are positive semidefinite. A proved literature result; the classical side of the correspondence.
-- source:
--   https://assumptionsofphysics.org/problems/011-QuantumMomentProblem

import Mathlib
import Definitions.hex_ff.hex_90.Def_QuantumMoment_Framework

namespace QuantumMoment
theorem hamburger_moment_problem (m : ℕ → ℝ) :
    (∃ μ : MeasureTheory.Measure ℝ,
      ∀ n, MeasureTheory.Integrable (fun x : ℝ => x ^ n) μ ∧ m n = ∫ x, x ^ n ∂μ) ↔
      ∀ N : ℕ, Matrix.PosSemidef (fun i j : Fin N => m (i.val + j.val)) := by sorry
end QuantumMoment
