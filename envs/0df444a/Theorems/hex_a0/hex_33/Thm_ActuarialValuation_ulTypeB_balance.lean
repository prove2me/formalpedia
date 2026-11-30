-- Prove2me | Theorems.hex_a0.hex_33.Thm_ActuarialValuation_ulTypeB_balance
-- name    : ActuarialValuation.ulTypeB_balance
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:35:45.311834+00:00
-- url     : https://prove2.me/theorems/a0331398-0946-4b6f-bd4f-02063fc20d34
-- title:
--   Type A and B mortality strain and explicit guarantee: ulTypeB_balance
-- statement:
--   Type B closing account plus separately charged mortality cost recovers earned account funds.
--
--   Mathematical relation:
--
--   $$
--   ulTypeB\_balance
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 13 and 20, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.wiley-vch.de/en?isbn=9780471392903&option=com_eshop&title=Investment+Guarantees&view=product. The proposed model is rooted in Promislow chapter 13 and 20. The target Lean identity is an original derivation, not a verbatim published result. Published source page 201 concerns universal-life account valuation; this item is an original formal derived statement.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_2a.hex_9c.Def_actuarial_ulTypeBNext
import Definitions.hex_14.hex_06.Def_actuarial_ulEarned

namespace ActuarialValuation

theorem ulTypeB_balance (account prem expense flat interest mortality face : ℝ) : ulTypeBNext account prem expense flat interest mortality face + mortality*face = ulEarned account prem expense flat interest := by sorry

end ActuarialValuation
