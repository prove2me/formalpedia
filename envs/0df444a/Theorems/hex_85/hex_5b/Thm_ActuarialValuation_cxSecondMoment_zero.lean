-- Prove2me | Theorems.hex_85.hex_5b.Thm_ActuarialValuation_cxSecondMoment_zero
-- name    : ActuarialValuation.cxSecondMoment_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T13:57:14.762988+00:00
-- url     : https://prove2.me/theorems/855b93db-39cd-4e3e-bd7b-fbd3f2a9046a
-- title:
--   Finite count, severity and convolution transforms: cxSecondMoment_zero
-- statement:
--   The raw second moment vanishes for an empty finite support. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   m_{2,0}=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 393. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 21, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; H. H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796. Parent topic: Compound aggregate risk: convolution and probability generating functions, zero claim severity mass, first two moments and (a,b,0) Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_67.hex_10.Def_actuarial_cxSecondMoment

namespace ActuarialValuation

theorem cxSecondMoment_zero (f : ℕ → ℝ) : cxSecondMoment f 0 = 0 := by sorry

end ActuarialValuation
