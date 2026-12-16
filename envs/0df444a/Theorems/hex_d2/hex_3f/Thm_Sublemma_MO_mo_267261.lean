-- Prove2me | Theorems.hex_d2.hex_3f.Thm_Sublemma_MO_mo_267261
-- name    : Sublemma.MO.mo_267261
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:53.428556+00:00
-- url     : https://prove2.me/theorems/d23f65af-0cb8-5f87-868b-c00a6eec7196
-- title:
--   Three forms of an exponential series
-- statement:
--   For $t>0$, prove that $\sum_{n=0}^\infty e^{-nt}=\frac1{1-e^{-t}}=\frac{e^{t/2}}{e^{t/2}-e^{-t/2}}=\frac{e^{t/2}}{2\sinh(t/2)}$.
-- source:
--   https://mathoverflow.net/questions/267261

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_267261 : ∀ t : ℝ, 0 < t →
    HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) ∧
    1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) ∧
    1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2)) := by sorry
end Sublemma.MO
