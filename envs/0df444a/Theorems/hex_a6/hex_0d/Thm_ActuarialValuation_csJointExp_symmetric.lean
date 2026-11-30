-- Prove2me | Theorems.hex_a6.hex_0d.Thm_ActuarialValuation_csJointExp_symmetric
-- name    : ActuarialValuation.csJointExp_symmetric
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:40:52.511049+00:00
-- url     : https://prove2.me/theorems/a60dc392-7fef-4a34-8579-612e3e7660ae
-- title:
--   Independent-shock Marshall–Olkin survivor law: csJointExp_symmetric
-- statement:
--   Relabelling the lives and swapping deadlines does not change the modeled joint survival probability.
--
--   Mathematical relation:
--
--   $$
--   csJointExp\_symmetric
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 11, 17 and 19, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://doi.org/10.1080/01621459.1967.10482885. The proposed model is rooted in Promislow chapter 11, 17 and 19. The target Lean identity is an original derivation, not a verbatim published result. Published source page 271 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_f3.hex_1c.Def_actuarial_csJointExp

namespace ActuarialValuation

theorem csJointExp_symmetric (a b c s t : ℝ) : csJointExp a b c s t = csJointExp b a c t s := by sorry

end ActuarialValuation
