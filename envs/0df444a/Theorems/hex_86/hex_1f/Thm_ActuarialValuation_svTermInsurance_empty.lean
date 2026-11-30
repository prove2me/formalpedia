-- Prove2me | Theorems.hex_86.hex_1f.Thm_ActuarialValuation_svTermInsurance_empty
-- name    : ActuarialValuation.svTermInsurance_empty
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:22:04.478326+00:00
-- url     : https://prove2.me/theorems/861f66f7-cfef-4431-b5d9-b492a3818e17
-- title:
--   Discrete failure masses and finite life expectancy: svTermInsurance_empty
-- statement:
--   Zero coverage years imply no term-insurance death benefit payments.
--
--   Mathematical relation:
--
--   $$
--   svTermInsurance\_empty
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 14, 8 and Appendix A, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.actuaries.org.uk/system/files/field/document/Technical%20Workshop%20October%202019%20Slide%20Deck.pdf. Published source page 211 of Promislow's 2015 edition provides the thematic mathematical context. The target Lean identity is an original derivation, not a verbatim published result.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_0f.hex_b0.Def_actuarial_svFiniteTermInsurance

namespace ActuarialValuation

theorem svTermInsurance_empty (p d : ℕ → ℝ) : svFiniteTermInsurance p d 0 = 0 := by sorry

end ActuarialValuation
