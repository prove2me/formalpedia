-- Prove2me | Theorems.hex_73.hex_dd.Thm_OpenProblems_QEDM131_claim
-- name    : OpenProblems.QEDM131.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:32.888606+00:00
-- url     : https://prove2.me/theorems/73ddc3fe-0be2-58f9-95ac-a1076fdb25c6
-- title:
--   Is the 4-sphere algorithmically recognizable?
-- statement:
--   A bistellar move on a finite pure 4-dimensional simplicial complex $K$ (vertices in $\mathbb N$, given by facets) replaces $A*\partial B$ by $\partial A*B$, where $A\cap B=\emptyset$, $|A\cup B|=6$, $|A|,|B|\ge1$, $A\in K$, $\mathrm{lk}_K(A)=\partial B$ and $B\notin K$ (for $|B|=1$: a fresh vertex). Let $\mathcal S$ be the set of finite complexes isomorphic to one obtained from $\partial\Delta^5$ by finitely many bistellar moves; by Pachner's theorem these are exactly the combinatorial triangulations of the PL 4-sphere. Decide whether $\mathcal S$ is a decidable set. Board claim (either direction accepted): give an algorithm deciding membership in $\mathcal S$, or prove that none exists.
-- source:
--   QED open problem QED-M131, https://floration.github.io/QED/#QED-M131

import Mathlib
import Definitions.hex_13.hex_02.Def_QED_M131

namespace OpenProblems.QEDM131
theorem claim : Claim := by sorry
end OpenProblems.QEDM131
