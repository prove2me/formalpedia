-- Prove2me | Theorems.hex_78.hex_28.Thm_ActuarialValuation_ulCredited_floor
-- name    : ActuarialValuation.ulCredited_floor
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:35:02.558789+00:00
-- url     : https://prove2.me/theorems/782863fc-eb49-46cc-b2fe-8818aa6ea78e
-- title:
--   Monthly account premium expenses and insurance charges: ulCredited_floor
-- statement:
--   A contractual credited-interest floor is respected for any observed market return.
--
--   Mathematical relation:
--
--   $$
--   ulCredited\_floor
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 13 and 20, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.wiley-vch.de/en?isbn=9780471392903&option=com_eshop&title=Investment+Guarantees&view=product. The proposed model is rooted in Promislow chapter 13 and 20. The target Lean identity is an original derivation, not a verbatim published result. Published source page 201 concerns universal-life account valuation; this item is an original formal derived statement.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a2.hex_d7.Def_actuarial_ulCreditedRate

namespace ActuarialValuation

theorem ulCredited_floor (market participation floor cap : ℝ) : floor≤ulCreditedRate market participation floor cap := by sorry

end ActuarialValuation
