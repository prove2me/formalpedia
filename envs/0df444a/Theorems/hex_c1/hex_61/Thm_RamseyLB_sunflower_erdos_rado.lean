-- Prove2me | Theorems.hex_c1.hex_61.Thm_RamseyLB_sunflower_erdos_rado
-- name    : RamseyLB.sunflower_erdos_rado
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-04T22:50:52.220706+00:00
-- url     : https://prove2.me/theorems/c161e929-9b9c-5482-b2dc-d76f60f4e348
-- title:
--   Erdős–Rado sunflower lemma (1960): $(r-1)^d$ is a sunflower number
-- statement:
--   ## Milestone 2 — The Erdős–Rado sunflower lemma (1960), quantitative form
--
--   **Statement.** `MinKCutII.Main.IsSunflowerBound d r ((r - 1) ^ d)`: every family
--   of more than $(r-1)^d$ sets, each of cardinality at most $d$, contains an
--   $r$-sunflower — $r$ members ("petals") whose pairwise intersections are all the
--   same set (the "core").
--
--   Verbatim (Erdős–Rado 1960, *Intersection theorems for systems of sets*, the
--   $\Delta$-system lemma in its sunflower reading): a family of more than
--   $(r-1)^d$ sets of size at most $d$ contains $r$ sets whose pairwise
--   intersections are all equal.
--
--   Verbatim (its role in complexity, CCC 2025): *"To prove his lower bound,
--   Razborov used the sunflower lemma of Erdős and Rado, bringing it to the
--   attention of the theoretical computer science community."*
--
--   Modeling: the extremal homogeneity property of the mission's title. Proved by
--   induction on $d$: repeatedly shrink the family by replacing petals with cores
--   (the "wide sunflower" argument). The published `IsSunflowerBound` quantifies
--   over all finite families of sets of size at most `d`, so the statement is the
--   classical quantitative lemma, not the conjectural $O(\log d)^d$ improvement.
-- source:
--   P. Erdős, R. Rado, "Intersection theorems for systems of sets", J. London Math. Soc. 35 (1960), 85–90, https://doi.org/10.1112/jlms/s1-35.1.85

import Definitions.hex_24.hex_08.Def_ramsey_lb_core

namespace RamseyLB

open MinKCutII.Main

/-- **Erdős–Rado sunflower lemma (1960), quantitative form.** `(r - 1) ^ d` is a
sunflower number: every family of more than `(r - 1) ^ d` sets, each of
cardinality at most `d`, contains an `r`-sunflower (petals whose pairwise
intersections all equal the core) — the extremal homogeneity property powering
Razborov's method. -/
theorem sunflower_erdos_rado (d r : ℕ) :
    IsSunflowerBound d r ((r - 1) ^ d) := by
  sorry

end RamseyLB
