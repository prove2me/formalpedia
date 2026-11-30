-- Prove2me | Theorems.hex_5b.hex_47.Thm_ActuarialValuation_tailStopLoss_antitone
-- name    : ActuarialValuation.tailStopLoss_antitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:39:58.434531+00:00
-- url     : https://prove2.me/theorems/5b47f4a6-d2f3-4ff1-9a13-9bfac4b5b1f2
-- title:
--   Finite stop-loss and Rockafellar-Uryasev threshold objective: tailStopLoss_antitone
-- statement:
--   Ceded premium is nonincreasing in the insured deductible. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   t\le u\Rightarrow SL_n(u)\le SL_n(t)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. Rockafellar and Uryasev, Optimization of Conditional Value-at-Risk (1999 preprint, later Journal of Risk 2000), equation 4 and Theorem 1, page 5, https://sites.math.washington.edu/~rtr/papers/rtr179-CVaR1.pdf; Rockafellar and Uryasev, Journal of Risk (2000), https://econpapers.repec.org/RePEc:rsk:journ4:2161159. Parent topic: Finite discrete loss distributions, excess-of-loss functionals and Rockafellar-Uryasev conditional value-at-risk auxiliary threshold objective. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://sites.math.washington.edu/~rtr/papers/rtr179-CVaR1.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_7c.hex_4c.Def_actuarial_tailStopLoss

namespace ActuarialValuation

theorem tailStopLoss_antitone (p : ℕ → ℝ) (n : ℕ) (t u : ℝ) (ht : t ≤ u) (hp : ∀ k ∈ Finset.range (n+1), 0 ≤ p k) : tailStopLoss p n u ≤ tailStopLoss p n t := by sorry

end ActuarialValuation
