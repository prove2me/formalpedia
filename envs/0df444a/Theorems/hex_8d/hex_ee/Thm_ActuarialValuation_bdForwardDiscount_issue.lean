-- Prove2me | Theorems.hex_8d.hex_ee.Thm_ActuarialValuation_bdForwardDiscount_issue
-- name    : ActuarialValuation.bdForwardDiscount_issue
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:33:08.517584+00:00
-- url     : https://prove2.me/theorems/8dee225a-3ed4-43f3-9555-ff29b2ae3d05
-- title:
--   Deterministic zero-coupon bonds and forward discounts: bdForwardDiscount_issue
-- statement:
--   With discount at issue normalised to one, the forward discount from time zero equals the spot discount.
--
--   Mathematical relation:
--
--   $$
--   bdForwardDiscount\_issue
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 2.12–2.13 and 20.13, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.jstor.org/stable/2951677. The proposed model is rooted in Promislow chapter 2.12–2.13 and 20.13. The target Lean identity is an original derivation, not a verbatim published result. Published source page 367 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_f3.hex_63.Def_actuarial_bdForwardDiscount

namespace ActuarialValuation

theorem bdForwardDiscount_issue (D : ℕ → ℝ) (t : ℕ) (h0 : D 0 = 1) : bdForwardDiscount D 0 t = D t := by sorry

end ActuarialValuation
