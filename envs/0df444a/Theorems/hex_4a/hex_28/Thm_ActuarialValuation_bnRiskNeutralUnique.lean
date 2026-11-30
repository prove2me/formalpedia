-- Prove2me | Theorems.hex_4a.hex_28.Thm_ActuarialValuation_bnRiskNeutralUnique
-- name    : ActuarialValuation.bnRiskNeutralUnique
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:33:50.143722+00:00
-- url     : https://prove2.me/theorems/4a282016-5c60-40a4-9716-641b0c61406e
-- title:
--   One-period market no-arbitrage and risk-neutral probability: bnRiskNeutralUnique
-- statement:
--   The one-period stock martingale equation uniquely determines the risk-neutral up-state probability.
--
--   Mathematical relation:
--
--   $$
--   bnRiskNeutralUnique
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 20.1–20.11, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://doi.org/10.1016/0304-405X(79)90015-1. The proposed model is rooted in Promislow chapter 20.1–20.11. The target Lean identity is an original derivation, not a verbatim published result. Published source page 339 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b8.hex_e5.Def_actuarial_bnRiskNeutralProb

namespace ActuarialValuation

theorem bnRiskNeutralUnique (u d R q : ℝ) (hud : u ≠ d) (h : q*u+(1-q)*d=R) : q=bnRiskNeutralProb u d R := by sorry

end ActuarialValuation
