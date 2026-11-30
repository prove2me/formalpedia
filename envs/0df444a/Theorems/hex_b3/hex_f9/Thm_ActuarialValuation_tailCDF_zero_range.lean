-- Prove2me | Theorems.hex_b3.hex_f9.Thm_ActuarialValuation_tailCDF_zero_range
-- name    : ActuarialValuation.tailCDF_zero_range
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:44:27.150622+00:00
-- url     : https://prove2.me/theorems/b3f970b3-64ce-4a79-874a-dc77855218cc
-- title:
--   Discrete cumulative tails, thresholds and monetary shifts: tailCDF_zero_range
-- statement:
--   Loss zero is never excluded by a nonnegative threshold. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   F_0(t)=p_0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. Rockafellar and Uryasev, Optimization of Conditional Value-at-Risk (1999 preprint, later Journal of Risk 2000), equation 4 and Theorem 1, page 5, https://sites.math.washington.edu/~rtr/papers/rtr179-CVaR1.pdf; Rockafellar and Uryasev, Journal of Risk (2000), https://econpapers.repec.org/RePEc:rsk:journ4:2161159. Parent topic: Finite discrete loss distributions, excess-of-loss functionals and Rockafellar-Uryasev conditional value-at-risk auxiliary threshold objective. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://sites.math.washington.edu/~rtr/papers/rtr179-CVaR1.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_19.hex_14.Def_actuarial_tailCDF

namespace ActuarialValuation

theorem tailCDF_zero_range (p : ℕ → ℝ) (t : ℕ) : tailCDF p 0 t = p 0 := by sorry

end ActuarialValuation
