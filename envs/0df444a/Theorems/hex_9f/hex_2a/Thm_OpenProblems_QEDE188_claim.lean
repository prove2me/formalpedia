-- Prove2me | Theorems.hex_9f.hex_2a.Thm_OpenProblems_QEDE188_claim
-- name    : OpenProblems.QEDE188.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:58:13.828463+00:00
-- url     : https://prove2.me/theorems/9f2a2aa8-8d20-5626-8ab2-799113c6a6a9
-- title:
--   Is the order of vanishing at 1 of a ±1 polynomial O(log n)?
-- statement:
--   Let $N(m)$ be the least $n$ such that some $p(x)=\sum_{j=0}^{n-1}\varepsilon_jx^j$ with all $\varepsilon_j\in\{\pm1\}$ is divisible by $(x-1)^m$ (finite, since $N(m)\le2^m$). Because $p(x)q(x^{N(a)})$ shows $N(a+b)\le N(a)N(b)$, the limit $\rho=\lim_m N(m)^{1/m}=\inf_m N(m)^{1/m}$ exists, and $1\le\rho\le240^{1/10}\approx1.730$, while Boyd proved $N(m)\ge e^{(1+o(1))\sqrt m}$. Decide whether $\rho>1$. Equivalently: is there $C$ such that every Littlewood polynomial of length $n\ge2$ has a zero at $1$ of multiplicity at most $C\log n$?
-- source:
--   QED open problem QED-E188, https://floration.github.io/QED/#QED-E188

import Mathlib
import Definitions.hex_8b.hex_55.Def_QED_E188

namespace OpenProblems.QEDE188
theorem claim : Claim := by sorry
end OpenProblems.QEDE188
