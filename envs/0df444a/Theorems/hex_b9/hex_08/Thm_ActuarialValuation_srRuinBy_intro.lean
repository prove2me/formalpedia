-- Prove2me | Theorems.hex_b9.hex_08.Thm_ActuarialValuation_srRuinBy_intro
-- name    : ActuarialValuation.srRuinBy_intro
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:06:48.926828+00:00
-- url     : https://prove2.me/theorems/b908c9bc-e90b-4097-bf12-995a652aa4af
-- title:
--   Embedded Poisson-arrival capital paths and first-passage partition: srRuinBy_intro
-- statement:
--   Failure by horizon is witnessed by any failed arrival no later than N. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   U_n=u+c\sum_{j<n}W_j-\sum_{j<n}Y_j
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Hanspeter Schmidli, Risk Theory (2017), https://link.springer.com/book/10.1007/978-3-319-72005-0; probability ruin bound overview https://www.mdpi.com/2227-9091/12/2/28. Parent topic: Actual compound-Poisson embedded arrival paths, measurable first ruin events, disjoint first-hit times, deficit and conditional stopped-exponential Lundberg bound. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.mdpi.com/2227-9091/12/2/28

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_c2.hex_5a.Def_actuarial_srRuinAt
import Definitions.hex_af.hex_38.Def_actuarial_srRuinBy

namespace ActuarialValuation

theorem srRuinBy_intro {Ω : Type*} (u c : ℝ) (W Y : ℕ → Ω → ℝ) (n N : ℕ) (ω : Ω) (hn : n≤N) (hr : srRuinAt u c W Y n ω) : srRuinBy u c W Y N ω := by sorry

end ActuarialValuation
