-- Prove2me | Theorems.hex_da.hex_98.Thm_ActuarialValuation_nhDeathPV_deriv
-- name    : ActuarialValuation.nhDeathPV_deriv
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:21:30.603024+00:00
-- url     : https://prove2.me/theorems/da989501-5cc5-4183-9c59-1db9e3dfe206
-- title:
--   Cause-contingent insurance and integral Thiele reserves: nhDeathPV_deriv
-- statement:
--   Differentiating the independently specified integral produces the nonhomogeneous competing-exit payment term. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   V'(t)=(\delta+\lambda(t))V(t)-\lambda(t)\bigl(pB_1+(1-p)B_2\bigr)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 30. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Frederik Møller and colleagues, Multi-state modeling in the mathematics of life insurance, https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Nonstationary linear hazard, competing exits, absorbing three-state transition laws and differentiable integral prospective reserves. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_57.hex_57.Def_actuarial_nhIntensity
import Definitions.hex_e2.hex_74.Def_actuarial_nhCauseBenefit
import Definitions.hex_15.hex_d9.Def_actuarial_nhDeathPV

namespace ActuarialValuation

theorem nhDeathPV_deriv (a b p δ B1 B2 T t : ℝ) : HasDerivAt (nhDeathPV a b p δ B1 B2 T) ((δ+nhIntensity a b t)*nhDeathPV a b p δ B1 B2 T t-nhIntensity a b t*nhCauseBenefit p B1 B2) t := by sorry

end ActuarialValuation
