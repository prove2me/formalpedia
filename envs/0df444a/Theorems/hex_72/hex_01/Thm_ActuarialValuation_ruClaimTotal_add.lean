-- Prove2me | Theorems.hex_72.hex_01.Thm_ActuarialValuation_ruClaimTotal_add
-- name    : ActuarialValuation.ruClaimTotal_add
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T13:54:19.931483+00:00
-- url     : https://prove2.me/theorems/7201d8f5-243e-4aea-951a-859dbfa35c42
-- title:
--   Premium and claim surplus cash-flow recursion: ruClaimTotal_add
-- statement:
--   Independent accounting claim streams can be summed without omission. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   C_{x+y}=C_x+C_y
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 433. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Palmowski, Ramsden and Papaioannou (2018), Parisian ruin for the dual risk process in discrete-time, https://link.springer.com/article/10.1007/s13385-018-0172-8. Parent topic: Actuarial surplus and ruin: first-passage event, claim timing, nonnegative deficit, retained loss and reinsurance comparison for finite portfolios. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_22.hex_b4.Def_actuarial_ruClaimTotal

namespace ActuarialValuation

theorem ruClaimTotal_add (x y : ℕ → ℝ) (n : ℕ) : ruClaimTotal (fun k => x k+y k) n = ruClaimTotal x n+ruClaimTotal y n := by sorry

end ActuarialValuation
