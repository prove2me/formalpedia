-- Prove2me | Theorems.hex_b0.hex_72.Thm_ActuarialValuation_csMarginalOne_start
-- name    : ActuarialValuation.csMarginalOne_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:39:54.547119+00:00
-- url     : https://prove2.me/theorems/b072398a-657f-4dc8-be67-52159157280c
-- title:
--   Independent-shock Marshall–Olkin survivor law: csMarginalOne_start
-- statement:
--   Each observed life has unit marginal survivor factor at duration zero.
--
--   Mathematical relation:
--
--   $$
--   csMarginalOne\_start
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 11, 17 and 19, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://doi.org/10.1080/01621459.1967.10482885. The proposed model is rooted in Promislow chapter 11, 17 and 19. The target Lean identity is an original derivation, not a verbatim published result. Published source page 271 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_f7.hex_92.Def_actuarial_csMarginalOneExp

namespace ActuarialValuation

theorem csMarginalOne_start (a c : ℝ) : csMarginalOneExp a c 0 = 1 := by sorry

end ActuarialValuation
