-- Prove2me | Theorems.hex_ab.hex_dd.Thm_ParetoTiers_corollary_1
-- name    : ParetoTiers.corollary_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:44:14.377017+00:00
-- url     : https://prove2.me/theorems/abdd1ae8-20e3-563d-bffc-06fc876022c4
-- title:
--   Corollary 1 — no strict Pareto improvement with two tiers
-- statement:
--   For every type distribution $G$ and every feasible set $\mathcal F$ with the standing assumptions (no axiom), no $F$ with $|\mathrm{supp}(F)|=2$ is a strict Pareto improvement over $\delta_{Q_0}$.
--
--   Differences from the source: none.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Corollary 1, p. 15

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework

namespace ParetoTiers

open MeasureTheory

/-- **Corollary 1** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Corollary 1, p. 15, PDF 16). There does not exist a strict Pareto improvement
with two tiers.

**Formalization Note.** No axiom is assumed (the page states Corollary 1 bare and p. 14 notes
that even without Axiom 2 the threshold type cannot be strictly better off, as `E_F[Q] ≤ Q0`).
`𝓕` carries only the standing assumptions of Sections 2.2–2.3 (`IsFeasibleSet`); "two tiers" is
`|supp F| = 2` (Definition 1). -/
theorem corollary_1 (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (F : Measure ℝ) (h2 : numTiers F = 2) :
    ¬ IsStrictParetoImprovement T 𝓕 F := by sorry

end ParetoTiers
