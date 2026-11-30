-- Prove2me | Theorems.hex_7f.hex_a1.Thm_ActuarialValuation_pucActuarialLiability_zero
-- name    : ActuarialValuation.pucActuarialLiability_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T23:16:18.867984+00:00
-- url     : https://prove2.me/theorems/7fa1f9cc-da65-45bd-9a64-22c8c92943b3
-- title:
--   Actuarial liability and normal cost: pucActuarialLiability_zero
-- statement:
--   The funded past-service actuarial liability is zero before service accrual. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   AL_0=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. American Academy of Actuaries, Fundamentals of Pension Accounting and Funding (2004), https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf; IFoA GN26 Pension Fund Terminology (2006), https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-1.pdf; IMF, Conducting Stress Tests of Defined Benefit Pension Plans (2014), https://www.elibrary.imf.org/display/book/9781484368589/ch012.xml. Parent topic: Projected unit credit pension funding, service attribution, normal cost, actuarial liability and amortisation of unfunded pension liabilities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_86.hex_a7.Def_actuarial_pucActuarialLiability

namespace ActuarialValuation

theorem pucActuarialLiability_zero (u : ℕ → ℝ) (f : ℝ) : pucActuarialLiability u 0 f = 0 := by sorry

end ActuarialValuation
