-- Prove2me | Theorems.hex_63.hex_02.Thm_ParetoTiers_theorem_1
-- name    : ParetoTiers.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:47.24993+00:00
-- url     : https://prove2.me/theorems/6302118b-2b97-5ba3-ac34-bf425f6ade71
-- title:
--   Theorem 1 — under Axiom 2 no Pareto improvement has two tiers
-- statement:
--   For every type distribution $G$ and every feasible set $\mathcal F$ with the standing assumptions that satisfies Axiom 2 (Friction), no $F$ with $|\mathrm{supp}(F)|=2$ is a Pareto improvement over $\delta_{Q_0}$: some type is strictly worse off, or no positive mass of types is strictly better off.
--
--   Differences from the source: none.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Theorem 1, p. 11

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms

namespace ParetoTiers

open MeasureTheory

/-- **Theorem 1** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Theorem 1, p. 11, PDF 12). Under Axiom 2, there does not exist a Pareto
improvement with two tiers.

**Formalization Note.** For every type distribution `G` and every feasible set `𝓕` satisfying the
standing assumptions (`IsFeasibleSet`) and Axiom 2, no `F` with `|supp F| = 2` is a Pareto
improvement over `δ_{Q0}`, `Q0 = equityQ 𝓕` (weak inequality for every type and strict inequality
on a set of types of positive `G`-mass). -/
theorem theorem_1 (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (hA2 : Axiom2 𝓕) (F : Measure ℝ) (h2 : numTiers F = 2) :
    ¬ IsParetoImprovement T 𝓕 F := by sorry

end ParetoTiers
