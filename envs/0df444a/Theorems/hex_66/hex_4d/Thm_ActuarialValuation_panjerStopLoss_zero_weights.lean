-- Prove2me | Theorems.hex_66.hex_4d.Thm_ActuarialValuation_panjerStopLoss_zero_weights
-- name    : ActuarialValuation.panjerStopLoss_zero_weights
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T08:01:28.353283+00:00
-- url     : https://prove2.me/theorems/664d77fc-2363-43f2-97b1-fa2641ca154c
-- title:
--   Finite aggregate loss reserve and stop-loss valuation: panjerStopLoss_zero_weights
-- statement:
--   If no aggregate claim outcome has positive weight, the truncated ceded expectation is zero. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   SL(0)=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 22. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions, ASTIN Bulletin 12 (1981), pp. 22-26, https://www.casact.org/sites/default/files/database/astin_vol12no1_22.pdf; Sundt and Jewell, Further Results on Recursive Evaluation of Compound Distributions, ASTIN Bulletin 12 (1981), https://www.casact.org/sites/default/files/database/astin_vol12no1_27.pdf. Parent topic: Finite lattice claim severities, compound Poisson aggregate claim coefficients and Panjer recurrence with strictly positive claim sizes. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/astin_vol12no1_22.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_62.hex_a3.Def_actuarial_panjerStopLoss

namespace ActuarialValuation

theorem panjerStopLoss_zero_weights (n : ℕ) (d : ℝ) : panjerStopLoss (fun _ => (0 : ℝ)) n d = 0 := by sorry

end ActuarialValuation
