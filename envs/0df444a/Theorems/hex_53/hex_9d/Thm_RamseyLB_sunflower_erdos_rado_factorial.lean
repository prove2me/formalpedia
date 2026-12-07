-- Prove2me | Theorems.hex_53.hex_9d.Thm_RamseyLB_sunflower_erdos_rado_factorial
-- name    : RamseyLB.sunflower_erdos_rado_factorial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-06T15:40:17.541106+00:00
-- url     : https://prove2.me/theorems/539d8a85-4380-58b2-bb29-e549978794fb
-- title:
--   Erdős–Rado sunflower lemma (1960): $d!\,(r-1)^d$ is a sunflower number
-- statement:
--   Every family of more than $d!\,(r-1)^d$ finite sets, each of cardinality at most $d$, contains an $r$-sunflower: $r$ members whose pairwise intersections are all equal to one set, the core. This is the quantitative sunflower lemma of Erdős and Rado, the extremal statement behind Razborov's method of approximations.
--
--   **Formalization Note.** The statement is `MinKCutII.Main.IsSunflowerBound d r (d.factorial * (r - 1) ^ d)`, over finite families of finite subsets of $\mathbb{N}$. The subtraction $r-1$ is truncated, so for $r=0$ the bound is $d!\cdot 0^d$.
-- source:
--   P. Erdős, R. Rado, "Intersection theorems for systems of sets", J. London Math. Soc. 35 (1960), 85–90, https://doi.org/10.1112/jlms/s1-35.1.85

import Definitions.hex_24.hex_08.Def_ramsey_lb_core

namespace RamseyLB

open MinKCutII.Main

/-- **Erdős–Rado sunflower lemma (1960), quantitative form.** `d! * (r - 1) ^ d` is a
sunflower number: every family of more than `d! * (r - 1) ^ d` sets, each of
cardinality at most `d`, contains an `r`-sunflower (petals whose pairwise
intersections all equal the core). -/
theorem sunflower_erdos_rado_factorial (d r : ℕ) :
    IsSunflowerBound d r (d.factorial * (r - 1) ^ d) := by
  sorry

end RamseyLB
