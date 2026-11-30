-- Prove2me | Theorems.hex_81.hex_90.Thm_ActuarialValuation_pgAggregate_zero_atom
-- name    : ActuarialValuation.pgAggregate_zero_atom
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:52:06.188681+00:00
-- url     : https://prove2.me/theorems/8190d6ad-293f-433a-a411-103f3760325d
-- title:
--   Discrete severity powers and genuinely compounded frequency: pgAggregate_zero_atom
-- statement:
--   The actual aggregate zero atom is the full count PGF evaluated at zero-claim severity mass. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{The actual aggregate zero atom is the full count PGF evaluated} \\ \text{at zero-claim severity mass.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 397. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results on Recursive Evaluation of Compound Distributions, https://doi.org/10.1017/S0515036100006802; S. D. Promislow, Fundamentals of Actuarial Mathematics (2015), chapter 21. Parent topic: Finite-support Panjer counting law, severity convolution powers, aggregate distribution by genuine random-sum weights and corrected zero-severity Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/recursive-evaluation-of-a-family-of-compound-distributions/BD6628F3853600A8F79C6A45E92938CB

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b8.hex_85.Def_actuarial_pgAggregate
import Definitions.hex_8e.hex_57.Def_actuarial_pgCountPGF

namespace ActuarialValuation

theorem pgAggregate_zero_atom (p f : ℕ → ℝ) (m : ℕ) : pgAggregate p f m 0=pgCountPGF p m (f 0) := by sorry

end ActuarialValuation
