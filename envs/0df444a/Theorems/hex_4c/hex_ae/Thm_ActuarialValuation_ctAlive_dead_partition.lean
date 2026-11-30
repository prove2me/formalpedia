-- Prove2me | Theorems.hex_4c.hex_ae.Thm_ActuarialValuation_ctAlive_dead_partition
-- name    : ActuarialValuation.ctAlive_dead_partition
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:54:33.737064+00:00
-- url     : https://prove2.me/theorems/4cae0ba9-fe14-4141-9232-35fbb8ea75b7
-- title:
--   Continuous two-status Markov survival and semigroup: ctAlive_dead_partition
-- statement:
--   Probability is partitioned between alive and absorbing death. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \text{Probability is partitioned between alive and absorbing death.}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 324. Promislow (2015), Fundamentals of Actuarial Mathematics, Chapter 19, sections 19.3–19.6, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Norberg and colleagues, Markov models and Thiele's integral equations for the prospective reserve (1997), https://doi.org/10.1016/S0167-6687(97)00020-6; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Finite actuarial multi-state generator conservation, continuous-time mortality transition matrices, and an analytically derived absorbing-state prospective reserve equation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.sciencedirect.com/science/article/pii/S0167668797000206

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_f1.hex_51.Def_actuarial_ctAlive
import Definitions.hex_0f.hex_eb.Def_actuarial_ctDead

namespace ActuarialValuation

theorem ctAlive_dead_partition (mu t : ℝ) : ctAlive mu t+ctDead mu t=1 := by sorry

end ActuarialValuation
