-- Prove2me | Theorems.hex_a9.hex_b5.Thm_OpenProblems_QEDE159_claim
-- name    : OpenProblems.QEDE159.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:47:55.070704+00:00
-- url     : https://prove2.me/theorems/a9b5875f-c7fc-569f-8e19-2e8f1e6b1171
-- title:
--   Are the edges of a uniformly random forest negatively correlated?
-- statement:
--   For a finite simple graph $G=(V,E)$ let $\mathcal F$ be the set of acyclic subsets of $E$, and for $S\subseteq E$ let $N_S=\#\{F\in\mathcal F: S\subseteq F\}$, $N=|\mathcal F|$. Claim: for all distinct $e,f\in E$, $N_{\{e,f\}}\,N\le N_{\{e\}}\,N_{\{f\}}$. Known: $N_{\{e,f\}}N\le 2(1-1/|E|)\,N_{\{e\}}N_{\{f\}}$ (Huh-Schroter-Wang; Branden-Huh). Fallback unnamed sub-target: some absolute constant $c<2$ in place of 1.
-- source:
--   QED open problem QED-E159, https://floration.github.io/QED/#QED-E159

import Mathlib
import Definitions.hex_86.hex_0e.Def_QED_E159

namespace OpenProblems.QEDE159
theorem claim : Claim := by sorry
end OpenProblems.QEDE159
