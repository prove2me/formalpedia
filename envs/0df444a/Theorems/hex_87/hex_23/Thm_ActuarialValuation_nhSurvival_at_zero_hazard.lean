-- Prove2me | Theorems.hex_87.hex_23.Thm_ActuarialValuation_nhSurvival_at_zero_hazard
-- name    : ActuarialValuation.nhSurvival_at_zero_hazard
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:03:16.019986+00:00
-- url     : https://prove2.me/theorems/8723ded5-7259-4736-a478-c673b5c17e1b
-- title:
--   Nonstationary intensity, exact absorption and generator conservation: nhSurvival_at_zero_hazard
-- statement:
--   With no exits, every member remains active. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \lambda(t)=a+bt,\quad H(t)=at+\frac{bt^2}{2}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 30. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Frederik Møller and colleagues, Multi-state modeling in the mathematics of life insurance, https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Nonstationary linear hazard, competing exits, absorbing three-state transition laws and differentiable integral prospective reserves. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_fd.hex_5f.Def_actuarial_nhSurvival

namespace ActuarialValuation

theorem nhSurvival_at_zero_hazard (s t : ℝ) : nhSurvival 0 0 s t=1 := by sorry

end ActuarialValuation
