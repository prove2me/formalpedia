-- Prove2me | Theorems.hex_b8.hex_97.Thm_ActuarialValuation_bdFlatDiscount_positive
-- name    : ActuarialValuation.bdFlatDiscount_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:36:33.143239+00:00
-- url     : https://prove2.me/theorems/b8971338-ca98-4bea-9140-0c980876a65c
-- title:
--   Deterministic zero-coupon bonds and forward discounts: bdFlatDiscount_positive
-- statement:
--   Positive annual gross return yields positive finite-maturity discounts.
--
--   Mathematical relation:
--
--   $$
--   bdFlatDiscount\_positive
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 2.12–2.13 and 20.13, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.jstor.org/stable/2951677. The proposed model is rooted in Promislow chapter 2.12–2.13 and 20.13. The target Lean identity is an original derivation, not a verbatim published result. Published source page 367 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_47.hex_27.Def_actuarial_bdFlatDiscount

namespace ActuarialValuation

theorem bdFlatDiscount_positive (R : ℝ) (t : ℕ) (h : 0 < R) : 0 < bdFlatDiscount R t := by sorry

end ActuarialValuation
