-- Prove2me | Theorems.hex_81.hex_82.Thm_ActuarialValuation_srStochasticRuin_fundamental
-- name    : ActuarialValuation.srStochasticRuin_fundamental
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:25:22.055234+00:00
-- url     : https://prove2.me/theorems/81821acb-0ca6-4adb-a99b-f8fdb2a4eb81
-- title:
--   Stopped exponential-loss process and conditional Lundberg capital bound: srStochasticRuin_fundamental
-- statement:
--   The actual stochastic first-passage event and stopped exponential moment condition derive a nonvacuous ultimate Lundberg capital bound. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \mathbb{E}[M_{\tau\wedge N}]\le1\ \Longrightarrow\ \psi_N(u)\le e^{-Ru}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Hanspeter Schmidli, Risk Theory (2017), https://link.springer.com/book/10.1007/978-3-319-72005-0; probability ruin bound overview https://www.mdpi.com/2227-9091/12/2/28. Parent topic: Actual compound-Poisson embedded arrival paths, measurable first ruin events, disjoint first-hit times, deficit and conditional stopped-exponential Lundberg bound. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.mdpi.com/2227-9091/12/2/28

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_83.hex_e9.Def_actuarial_srRuinProbability
import Definitions.hex_4a.hex_79.Def_actuarial_srRuinProbabilityBy
import Definitions.hex_bd.hex_ce.Def_actuarial_srAdjustment
import Definitions.hex_00.hex_e8.Def_actuarial_srLundbergBound
import Definitions.hex_de.hex_b4.Def_actuarial_srStoppedExp
import Definitions.hex_70.hex_0e.Def_actuarial_srStoppedMoment

namespace ActuarialValuation

theorem srStochasticRuin_fundamental {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (lambda beta R u c : ℝ) (W Y : ℕ → Ω → ℝ) (hl : 0<lambda) (hb : 0<beta) (hc : 0<c) (hn : lambda<c*beta) (hR : R=srAdjustment lambda c beta) (hW : ∀ j, Measurable (W j)) (hY : ∀ j, Measurable (Y j)) (hint : ∀ N : ℕ, MeasureTheory.Integrable (srStoppedExp R u c W Y N) μ) (hstop : ∀ N, srStoppedMoment μ R u c W Y N≤1) : (0<srAdjustment lambda c beta) ∧ (∀ N, srRuinProbabilityBy μ u c W Y N≤srRuinProbability μ u c W Y) ∧ (srRuinProbability μ u c W Y≤srLundbergBound R u) := by sorry

end ActuarialValuation
