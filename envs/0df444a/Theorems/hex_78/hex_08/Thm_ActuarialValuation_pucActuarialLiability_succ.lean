-- Prove2me | Theorems.hex_78.hex_08.Thm_ActuarialValuation_pucActuarialLiability_succ
-- name    : ActuarialValuation.pucActuarialLiability_succ
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T23:17:09.286375+00:00
-- url     : https://prove2.me/theorems/7808ae61-6a88-4455-aa2a-22149d07be36
-- title:
--   Actuarial liability and normal cost: pucActuarialLiability_succ
-- statement:
--   Past-service liability increases by the normal cost of the newly attributed projected pension unit at fixed basis. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   AL_{n+1}=AL_n+NC_n
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. American Academy of Actuaries, Fundamentals of Pension Accounting and Funding (2004), https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf; IFoA GN26 Pension Fund Terminology (2006), https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-1.pdf; IMF, Conducting Stress Tests of Defined Benefit Pension Plans (2014), https://www.elibrary.imf.org/display/book/9781484368589/ch012.xml. Parent topic: Projected unit credit pension funding, service attribution, normal cost, actuarial liability and amortisation of unfunded pension liabilities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_86.hex_a7.Def_actuarial_pucActuarialLiability
import Definitions.hex_db.hex_b3.Def_actuarial_pucNormalCost

namespace ActuarialValuation

theorem pucActuarialLiability_succ (u : ℕ → ℝ) (n : ℕ) (f : ℝ) : pucActuarialLiability u (n+1) f = pucActuarialLiability u n f + pucNormalCost u n f := by sorry

end ActuarialValuation
