-- Prove2me | Theorems.hex_c5.hex_19.Thm_ActuarialValuation_ruStopLoss_zero_below
-- name    : ActuarialValuation.ruStopLoss_zero_below
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T14:01:39.551903+00:00
-- url     : https://prove2.me/theorems/c519e8f5-1174-4d35-a5c5-925dfc6bed78
-- title:
--   Stop-loss reinsurance, retained deficit and pathwise capital: ruStopLoss_zero_below
-- statement:
--   Claims below the attachment point create no reinsurer liability. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   X≤d⇒Y=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 433. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Palmowski, Ramsden and Papaioannou (2018), Parisian ruin for the dual risk process in discrete-time, https://link.springer.com/article/10.1007/s13385-018-0172-8. Parent topic: Actuarial surplus and ruin: first-passage event, claim timing, nonnegative deficit, retained loss and reinsurance comparison for finite portfolios. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c7.hex_90.Def_actuarial_ruStopLoss

namespace ActuarialValuation

theorem ruStopLoss_zero_below (x d : ℝ) (h : x ≤ d) : ruStopLoss x d = 0 := by sorry

end ActuarialValuation
