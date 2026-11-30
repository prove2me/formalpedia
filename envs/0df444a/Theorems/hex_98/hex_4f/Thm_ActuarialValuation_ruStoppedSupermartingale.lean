-- Prove2me | Theorems.hex_98.hex_4f.Thm_ActuarialValuation_ruStoppedSupermartingale
-- name    : ActuarialValuation.ruStoppedSupermartingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:35:30.742483+00:00
-- url     : https://prove2.me/theorems/984ff614-de76-4665-8451-c1c7bd45d16f
-- title:
--   Finite probability martingales and bounded stopping: ruStoppedSupermartingale
-- statement:
--   Nonpositive expected stopped increments imply a finite-horizon stopped supermartingale inequality.
--
--   Mathematical relation:
--
--   $$
--   ruStoppedSupermartingale
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 18 and 23, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://ocw.mit.edu/courses/18-440-probability-and-random-variables-spring-2014/resources/mit18_440s14_lecture35/. The proposed model is rooted in Promislow chapter 18 and 23. The target Lean identity is an original derivation, not a verbatim published result. Published source page 426 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_b3.hex_3a.Def_actuarial_ruExpectedStopped
import Definitions.hex_f0.hex_a1.Def_actuarial_ruStoppedIncrementMean
import Definitions.hex_bd.hex_00.Def_actuarial_ruMean

namespace ActuarialValuation

theorem ruStoppedSupermartingale {m : ℕ} (p : Fin m → ℝ) (X : ℕ → Fin m → ℝ) (τ : Fin m → ℕ) (N : ℕ) (hinc : ∀ k ∈ Finset.range N, ruStoppedIncrementMean p X τ k ≤ 0) : ruExpectedStopped p X τ N ≤ ruMean p (X 0) := by sorry

end ActuarialValuation
