-- Prove2me | Theorems.hex_b8.hex_8b.Thm_ParetoTiers_theorem_2_star
-- name    : ParetoTiers.theorem_2_star
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:06.074502+00:00
-- url     : https://prove2.me/theorems/b88bd517-bf99-581f-94dd-e93cd81245d2
-- title:
--   Theorem 2* — under Axioms 1 and 3* a strict Pareto improvement with three tiers exists
-- statement:
--   For every type distribution $G$ and every feasible set $\mathcal F$ with the standing assumptions that satisfies Axiom 1 and Axiom 3\* (Generalized Smoothness), there is $F\in\mathcal F$ with exactly three support points that is a strict Pareto improvement over $\delta_{Q_0}$. Neither Axiom 2 nor Axiom 3 is assumed.
--
--   Differences from the source:
--   - reading: ε_n ↓ 0 (Axiom 3*(i)) → ε n > 0 for all n, StrictAnti ε, ε → 0; reason: the usual meaning of ↓ 0; every positive null sequence has a strictly decreasing subsequence along which the L¹ convergence persists, so the reading is equivalent to ε_n > 0, ε_n → 0
--   - encoding: bounded nondecreasing h : [0,1] → ℝ → h : ℝ → ℝ with MonotoneOn h [0,1]; reason: a function nondecreasing on [0,1] is bounded by h(0) and h(1), so boundedness is implied; values outside [0,1] never enter the integrals
--   - encoding: sequences {(ε_n, F_n)}_{n=1}^∞ → sequences indexed by ℕ from 0; reason: Lean convention; reindexing
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Theorem 2*, p. 26 (proof in Appendix B.1)

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms

namespace ParetoTiers

open MeasureTheory

/-- **Theorem 2*** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Theorem 2*, p. 26, PDF 27; proof in Appendix B.1). Under Axioms 1 and 3*,
there exists a strict Pareto improvement with three tiers.

**Formalization Note.** For every type distribution `G` and every feasible set `𝓕` with the
standing assumptions (`IsFeasibleSet`) satisfying Axiom 1 and Axiom 3* (some continuous
`κ : [0,1] → ℝ₊₊` with conditions (i) and (ii)), some `F ∈ 𝓕` with `|supp F| = 3` is a strict Pareto
improvement over `δ_{Q0}`, `Q0 = equityQ 𝓕`. Neither Axiom 2 nor Axiom 3 is assumed. -/
theorem theorem_2_star (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (hA1 : Axiom1 𝓕) (hA3s : Axiom3Star T 𝓕) :
    ∃ F : Measure ℝ, numTiers F = 3 ∧ IsStrictParetoImprovement T 𝓕 F := by sorry

end ParetoTiers
