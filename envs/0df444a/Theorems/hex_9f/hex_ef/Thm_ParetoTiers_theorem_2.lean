-- Prove2me | Theorems.hex_9f.hex_ef.Thm_ParetoTiers_theorem_2
-- name    : ParetoTiers.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:57.477301+00:00
-- url     : https://prove2.me/theorems/9fef2dcb-e9f4-5a49-8b60-dfc4bd57252a
-- title:
--   Theorem 2 — under Axioms 1 and 3 a strict Pareto improvement with three tiers exists
-- statement:
--   For every type distribution $G$ (positive continuous density on $[\underline r,\bar r]\subset\mathbb R_+$, $\underline r<\bar r$) and every feasible set $\mathcal F\subseteq\Delta([0,1])$ with $\delta_{Q_0}\in\mathcal F$, $Q_0=\sup_{F\in\mathcal F}E_F[Q]$, that is closed under mean-preserving contractions (Axiom 1) and satisfies Smoothness (Axiom 3), there is $F\in\mathcal F$ with exactly three support points whose implementing mechanism gives every type $r\in[\underline r,\bar r]$ utility strictly above $rQ_0$.
--
--   Differences from the source: none.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Theorem 2, p. 11

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms

namespace ParetoTiers

open MeasureTheory

/-- **Theorem 2** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Theorem 2, p. 11, PDF 12). Under Axioms 1 and 3, there exists a strict Pareto
improvement with three tiers.

**Formalization Note.** For every type distribution `G` (positive continuous density on
`[r_, r̄] ⊂ ℝ₊`, `r_ < r̄`) and every feasible set `𝓕 ⊆ Δ([0,1])` with `δ_{Q0} ∈ 𝓕`
(`IsFeasibleSet`) satisfying Axiom 1 and Axiom 3, some `F ∈ 𝓕` with `|supp F| = 3` gives every
type `r ∈ [r_, r̄]` utility strictly above `rQ0`, `Q0 = equityQ 𝓕 = sup_{F ∈ 𝓕} E_F[Q]`. Axiom 2 is
not assumed. Only existence is asserted; the proof's equal tier masses `1/3` are not part of the
statement. -/
theorem theorem_2 (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (hA1 : Axiom1 𝓕) (hA3 : Axiom3 𝓕) :
    ∃ F : Measure ℝ, numTiers F = 3 ∧ IsStrictParetoImprovement T 𝓕 F := by sorry

end ParetoTiers
