-- Prove2me | Theorems.hex_9c.hex_ac.Thm_ActuarialValuation_pucTotalBenefit_zero
-- name    : ActuarialValuation.pucTotalBenefit_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T23:13:57.232705+00:00
-- url     : https://prove2.me/theorems/9cac67d4-0fdc-469f-88d0-a2528f120ee8
-- title:
--   Projected service and accrued benefits: pucTotalBenefit_zero
-- statement:
--   An empty past and future service ledger has zero pension. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   B_{0,0}=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. American Academy of Actuaries, Fundamentals of Pension Accounting and Funding (2004), https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf; IFoA GN26 Pension Fund Terminology (2006), https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-1.pdf; IMF, Conducting Stress Tests of Defined Benefit Pension Plans (2014), https://www.elibrary.imf.org/display/book/9781484368589/ch012.xml. Parent topic: Projected unit credit pension funding, service attribution, normal cost, actuarial liability and amortisation of unfunded pension liabilities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_0e.Def_actuarial_pucTotalBenefit

namespace ActuarialValuation

theorem pucTotalBenefit_zero (u : ℕ → ℝ) : pucTotalBenefit u 0 0 = 0 := by sorry

end ActuarialValuation
