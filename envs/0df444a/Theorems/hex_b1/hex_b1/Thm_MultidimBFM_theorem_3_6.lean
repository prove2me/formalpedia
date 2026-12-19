-- Prove2me | Theorems.hex_b1.hex_b1.Thm_MultidimBFM_theorem_3_6
-- name    : MultidimBFM.theorem_3_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:10.102581+00:00
-- url     : https://prove2.me/theorems/b1b18da3-10fb-5339-b0b7-e0ef13959682
-- title:
--   Theorem 3.6 — no budget-feasible mechanism beats (1 − 1/e)·OPT_Bench on every instance
-- statement:
--   For every $\beta>1-1/e$ there are an instance with an additive valuation $v$, additive cost functions and a budget $B>0$ such that every universally budget-feasible mechanism (an arbitrary probability distribution over deterministic budget-feasible mechanisms) has an additive cost profile $c$ with $\mathrm{OPT}_{Bench}(v,B,c)>0$ and expected value $<\beta\cdot\mathrm{OPT}_{Bench}(v,B,c)$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: additive cost functions (valid inputs, no no-overbidding) → the mechanism is budget feasible on C = all additive cost functions of each player (additiveCostClass); reason: the proof uses exactly these inputs
--   - reading: "M obtains value at most OPT_Alg(v, B, c)/α for some … c" → additionally 0 < OPT_Alg(v, B, c) at that c; reason: a ratio lower bound: with v ≡ 0 the printed sentence would hold for every mechanism; the proof’s bad inputs have positive optimum
--   - reading: "No budget-feasible mechanism" → universally budget-feasible mechanisms: probability measures on deterministic budget-feasible mechanisms (includes deterministic ones); reason: the paper’s randomized notion of budget feasibility with probability 1; the value is an expectation
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 3.6, p. 15, PDF 16; §A.2, pp. 43–45, PDF 44–46

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-- **Theorem 3.6** (follows from [4]; Neogi, Pashkovich and Swamy, Multidimensional
Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 3.6, p. 15, PDF 16; proof §A.2,
pp. 43–45, PDF 44–46). No budget-feasible mechanism can achieve value better than
`(1 − 1/e) · OPT_Bench(v, B, c)` on every instance, even with additive `v` and additive cost
functions.

**Formalization Note.** For every `β > 1 − 1/e` there is an instance (additive `v`, `B > 0`, the
class of all additive costs) such that every universally budget-feasible mechanism — an arbitrary
probability measure on deterministic budget-feasible mechanisms (`IsUnivBFMeasure`), which
includes deterministic ones — has an input with `OPT_Bench(c) > 0` and expected value
`< β · OPT_Bench(c)`. -/
theorem theorem_3_6 :
    ∀ β : ℝ, 1 - Real.exp (-1) < β → ∃ (n k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ μ : MeasureTheory.Measure (DetMech n k),
          IsUnivBFMeasure owner (additiveCostClass owner) B μ →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optBench owner v B c ∧
            univExpValue μ v c < β * optBench owner v B c := by sorry

end MultidimBFM
