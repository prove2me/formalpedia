-- Prove2me | Theorems.hex_69.hex_71.Thm_ActuarialValuation_pgAggregate_zero_freq
-- name    : ActuarialValuation.pgAggregate_zero_freq
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:51:32.859569+00:00
-- url     : https://prove2.me/theorems/6971cee6-3024-4c99-b486-2143c9378a4c
-- title:
--   Discrete severity powers and genuinely compounded frequency: pgAggregate_zero_freq
-- statement:
--   Zero count mass produces zero aggregate probability at every claim amount. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{Zero count mass produces zero aggregate probability at every} \\ \text{claim amount.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 397. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results on Recursive Evaluation of Compound Distributions, https://doi.org/10.1017/S0515036100006802; S. D. Promislow, Fundamentals of Actuarial Mathematics (2015), chapter 21. Parent topic: Finite-support Panjer counting law, severity convolution powers, aggregate distribution by genuine random-sum weights and corrected zero-severity Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/recursive-evaluation-of-a-family-of-compound-distributions/BD6628F3853600A8F79C6A45E92938CB

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b8.hex_85.Def_actuarial_pgAggregate

namespace ActuarialValuation

theorem pgAggregate_zero_freq (f : ℕ → ℝ) (m k : ℕ) : pgAggregate (fun _ => 0) f m k=0 := by sorry

end ActuarialValuation
