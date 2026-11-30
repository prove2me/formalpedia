-- Prove2me | Theorems.hex_62.hex_4f.Thm_ActuarialValuation_ruFirstRuin_at
-- name    : ActuarialValuation.ruFirstRuin_at
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T13:58:53.320635+00:00
-- url     : https://prove2.me/theorems/624f822b-14ba-4277-a4f8-2c02080a3656
-- title:
--   First passage and deficit at ruin: ruFirstRuin_at
-- statement:
--   First ruin requires actual negative surplus at the specified time. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   τ=n implies U_n<0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 433. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Palmowski, Ramsden and Papaioannou (2018), Parisian ruin for the dual risk process in discrete-time, https://link.springer.com/article/10.1007/s13385-018-0172-8. Parent topic: Actuarial surplus and ruin: first-passage event, claim timing, nonnegative deficit, retained loss and reinsurance comparison for finite portfolios. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_3a.hex_9c.Def_actuarial_ruRuinAt
import Definitions.hex_21.hex_c4.Def_actuarial_ruFirstRuin

namespace ActuarialValuation

theorem ruFirstRuin_at (u c : ℝ) (x : ℕ → ℝ) (n : ℕ) (h : ruFirstRuin u c x n) : ruRuinAt u c x n := by sorry

end ActuarialValuation
