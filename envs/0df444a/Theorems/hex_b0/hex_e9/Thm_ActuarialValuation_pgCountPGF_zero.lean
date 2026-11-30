-- Prove2me | Theorems.hex_b0.hex_e9.Thm_ActuarialValuation_pgCountPGF_zero
-- name    : ActuarialValuation.pgCountPGF_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:52:33.230744+00:00
-- url     : https://prove2.me/theorems/b0e9b42c-f2ce-4dad-bbc5-b81714efac1e
-- title:
--   Discrete severity powers and genuinely compounded frequency: pgCountPGF_zero
-- statement:
--   When only zero claims are possible the count generating polynomial is constant. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{When only zero claims are possible the count generating} \\ \text{polynomial is constant.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 397. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results on Recursive Evaluation of Compound Distributions, https://doi.org/10.1017/S0515036100006802; S. D. Promislow, Fundamentals of Actuarial Mathematics (2015), chapter 21. Parent topic: Finite-support Panjer counting law, severity convolution powers, aggregate distribution by genuine random-sum weights and corrected zero-severity Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/recursive-evaluation-of-a-family-of-compound-distributions/BD6628F3853600A8F79C6A45E92938CB

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_8e.hex_57.Def_actuarial_pgCountPGF

namespace ActuarialValuation

theorem pgCountPGF_zero (p : ℕ → ℝ) (z : ℝ) : pgCountPGF p 0 z = p 0 := by sorry

end ActuarialValuation
