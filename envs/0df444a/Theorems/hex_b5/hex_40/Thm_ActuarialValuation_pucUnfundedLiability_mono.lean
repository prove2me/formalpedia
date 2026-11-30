-- Prove2me | Theorems.hex_b5.hex_40.Thm_ActuarialValuation_pucUnfundedLiability_mono
-- name    : ActuarialValuation.pucUnfundedLiability_mono
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T06:09:16.957985+00:00
-- url     : https://prove2.me/theorems/b540d924-0889-441b-90ff-20d9c18b7462
-- title:
--   Funding shortfall and contribution amortisation: pucUnfundedLiability_mono
-- statement:
--   Higher pension promises cannot reduce an otherwise identical funding deficit. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   AL_1\le AL_2\Rightarrow UL_1\le UL_2
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. American Academy of Actuaries, Fundamentals of Pension Accounting and Funding (2004), https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf; IFoA GN26 Pension Fund Terminology (2006), https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-1.pdf; IMF, Conducting Stress Tests of Defined Benefit Pension Plans (2014), https://www.elibrary.imf.org/display/book/9781484368589/ch012.xml. Parent topic: Projected unit credit pension funding, service attribution, normal cost, actuarial liability and amortisation of unfunded pension liabilities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_54.hex_8c.Def_actuarial_pucUnfundedLiability

namespace ActuarialValuation

theorem pucUnfundedLiability_mono (al1 al2 assets : ℝ) (h : al1 ≤ al2) : pucUnfundedLiability al1 assets ≤ pucUnfundedLiability al2 assets := by sorry

end ActuarialValuation
