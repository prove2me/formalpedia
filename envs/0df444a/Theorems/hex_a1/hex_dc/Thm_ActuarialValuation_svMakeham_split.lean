-- Prove2me | Theorems.hex_a1.hex_dc.Thm_ActuarialValuation_svMakeham_split
-- name    : ActuarialValuation.svMakeham_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:25:38.946502+00:00
-- url     : https://prove2.me/theorems/a1dc2c5d-7009-4301-ab33-371a7b640deb
-- title:
--   Exponential Gompertz Makeham hazards and insurance valuation: svMakeham_split
-- statement:
--   Makeham integrated risk decomposes into background mortality and the Gompertz cumulative part.
--
--   Mathematical relation:
--
--   $$
--   svMakeham\_split
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 14, 8 and Appendix A, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.actuaries.org.uk/system/files/field/document/Technical%20Workshop%20October%202019%20Slide%20Deck.pdf. Published source page 211 of Promislow's 2015 edition provides the thematic mathematical context. The target Lean identity is an original derivation, not a verbatim published result.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_e9.hex_8b.Def_actuarial_svMakehamCumulativeHazard
import Definitions.hex_48.hex_20.Def_actuarial_svGompertzCumulativeHazard

namespace ActuarialValuation

theorem svMakeham_split (a b c t : ℝ) : svMakehamCumulativeHazard a b c t = a*t + svGompertzCumulativeHazard b c t := by sorry

end ActuarialValuation
