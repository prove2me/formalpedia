-- Prove2me | Theorems.hex_da.hex_7d.Thm_ActuarialValuation_nhIntensity_nonneg
-- name    : ActuarialValuation.nhIntensity_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:01:28.647008+00:00
-- url     : https://prove2.me/theorems/da7dd141-0db2-4319-a9eb-de67dd335a9e
-- title:
--   Nonstationary intensity, exact absorption and generator conservation: nhIntensity_nonneg
-- statement:
--   Nonnegative intercept, slope and time imply valid exit intensity. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_57.hex_57.Def_actuarial_nhIntensity

namespace ActuarialValuation

theorem nhIntensity_nonneg (a b t : ℝ) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t) : 0≤nhIntensity a b t := by sorry

end ActuarialValuation
