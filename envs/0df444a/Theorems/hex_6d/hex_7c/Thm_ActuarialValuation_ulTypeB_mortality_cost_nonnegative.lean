-- Prove2me | Theorems.hex_6d.hex_7c.Thm_ActuarialValuation_ulTypeB_mortality_cost_nonnegative
-- name    : ActuarialValuation.ulTypeB_mortality_cost_nonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:36:28.216086+00:00
-- url     : https://prove2.me/theorems/6d7c89e3-98ae-4115-a4f6-93ebdeb34027
-- title:
--   Type A and B mortality strain and explicit guarantee: ulTypeB_mortality_cost_nonnegative
-- statement:
--   Under nonnegative cost of insurance and face amount, the Type B account cannot exceed its pre-insurance earned balance.
--
--   Mathematical relation:
--
--   $$
--   ulTypeB\_mortality\_cost\_nonnegative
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

theorem ulTypeB_mortality_cost_nonnegative (account prem expense flat interest mortality face : ℝ) (hm : 0≤mortality) (hf : 0≤face) : ulTypeBNext account prem expense flat interest mortality face ≤ ulEarned account prem expense flat interest := by sorry

end ActuarialValuation
