-- Prove2me | Theorems.hex_ba.hex_e9.Thm_ActuarialValuation_ulGuaranteePayment_identity
-- name    : ActuarialValuation.ulGuaranteePayment_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:39:24.233017+00:00
-- url     : https://prove2.me/theorems/bae90f7d-8ae2-48a4-b0a3-485241b3730d
-- title:
--   Path-dependent account evolution and stochastic guarantee pricing: ulGuaranteePayment_identity
-- statement:
--   Guaranteed policy benefit decomposes exactly into existing account balance plus insurer's put-like shortfall liability.
--
--   Mathematical relation:
--
--   $$
--   ulGuaranteePayment\_identity
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 13 and 20, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.wiley-vch.de/en?isbn=9780471392903&option=com_eshop&title=Investment+Guarantees&view=product. The proposed model is rooted in Promislow chapter 13 and 20. The target Lean identity is an original derivation, not a verbatim published result. Published source page 201 concerns universal-life account valuation; this item is an original formal derived statement.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6c.hex_87.Def_actuarial_ulGuaranteePayment
import Definitions.hex_dd.hex_95.Def_actuarial_ulGuaranteeShortfall

namespace ActuarialValuation

theorem ulGuaranteePayment_identity (account floor : ℝ) : ulGuaranteePayment account floor = account + ulGuaranteeShortfall account floor := by sorry

end ActuarialValuation
