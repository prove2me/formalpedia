-- Prove2me | Theorems.hex_4a.hex_d0.Thm_LefebvreVariations_klee_walkup_five_ten_diameter_le_five
-- name    : LefebvreVariations.klee_walkup_five_ten_diameter_le_five
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:49:34.140906+00:00
-- url     : https://prove2.me/theorems/4ad003cf-36bf-5e5b-86de-cb8c176bd856
-- title:
--   Lefebvre's variations, No. 341 — on a theme by Klee and Walkup: every bounded 5-polytope with 10 facets has combinatorial diameter at most 5
-- statement:
--   Every bounded polyhedron in $\mathbb R^5$ with exactly $10$ facets has combinatorial diameter at most $5$: any two vertices are joined by a path of at most $5$ edges in the vertex–edge graph. In the usual notation, $\Delta_b(5,10)\le 5$.
--
--   For $d$-polytopes with $n$ facets the Hirsch conjecture predicted diameter at most $n-d$, and the case $n=2d$ is the $d$-step conjecture; Klee and Walkup proved that it holds for $d\le5$, with $\Delta_b(5,10)=5$. Here only the upper bound is stated. The matching lower bound, that some $5$-polytope with $10$ facets has two vertices at distance more than $4$, is not part of this statement.
--
--   **Formalization Note** The polytope is `Hirsch.Hpoly a b = {x | ∀ i, ⟪a i, x⟫ ≤ b i}` with `a : Fin 10 → EuclideanSpace ℝ (Fin 5)`. The hypothesis `KleeWalkup67.FiveStep.IsFacetPresentation a b` says that the set has nonempty interior and that every one of the `10` rows is irredundant, so the rows are in bijection with the facets; boundedness is assumed separately. `Hirsch.DiamLE P 5` says that any two extreme points are joined by a walk of exactly `5` steps, each step either stationary or along an edge, which is equivalent to graph distance at most `5`.
--
--   **Why this is a variation.** This varies KleeWalkup67.FiveStep.theorem_4_3 on the platform, an open theorem stating Delta_b(5,10)=5 as a conjunction. It keeps only the first conjunct, the upper bound (diameter at most 5); the parent also asserts that some 5-polytope with 10 facets has two vertices at distance more than 4, which is omitted here. The value H_b(10,5)=5 of Klee-Walkup was read in Santos's survey (Theorem 4.5); the original scanned paper was not readable, and the parent's formalisation was checked against it for hypotheses (facet presentation, bounded, 10 rows in R^5).
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   V. Klee and D. W. Walkup, The d-step conjecture for polyhedra of dimension d < 6, Acta Math. 117 (1967), 53-78, Theorem 4.3 (Delta_b(5,10) = 5; theorem number and page 72 taken from the platform's parent, the scanned paper could not be read). The value H_b(10,5) = 5 attributed to Klee-Walkup [KW67] was read in F. Santos, Recent progress on the combinatorial diameter of polytopes and simplicial complexes, TOP 21 (2013), arXiv:1307.5900, Theorem 4.5 (where H_b(n,d) is the maximum diameter of bounded d-polytopes with n facets).

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

open scoped RealInnerProductSpace

namespace LefebvreVariations

/-- Upper bound half of `Δb(5, 10) = 5` (Klee–Walkup): every bounded `5`-dimensional polytope with
`10` facets has combinatorial diameter at most `5`. The matching lower bound (some such polytope
has two vertices at distance more than `4`) is not stated here. -/
theorem klee_walkup_five_ten_diameter_le_five
    (a : Fin 10 → EuclideanSpace ℝ (Fin 5)) (b : Fin 10 → ℝ)
    (hF : KleeWalkup67.FiveStep.IsFacetPresentation a b)
    (hB : Bornology.IsBounded (Hirsch.Hpoly a b)) :
    Hirsch.DiamLE (Hirsch.Hpoly a b) 5 := by
  sorry

end LefebvreVariations
