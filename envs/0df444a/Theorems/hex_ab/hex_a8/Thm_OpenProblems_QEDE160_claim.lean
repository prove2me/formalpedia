-- Prove2me | Theorems.hex_ab.hex_a8.Thm_OpenProblems_QEDE160_claim
-- name    : OpenProblems.QEDE160.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:48:26.067862+00:00
-- url     : https://prove2.me/theorems/aba804ba-7980-4c38-920d-42098a061946
-- title:
--   Random 2-complexes are not simply connected at density c/sqrt(n)
-- statement:
--   Let $Y\sim Y_2(n,p)$: complete 1-skeleton on $[n]$, each 2-face included independently with probability $p$. Then $\pi_1(Y)\cong\langle g_{ij}\ (1\le i<j\le n)\mid g_{1j}=1\ (2\le j\le n);\ g_{ij}g_{jk}=g_{ik}\ \text{for each 2-face }\{i<j<k\}\in Y\rangle$. Prove: there exists $c>0$ such that $\Pr[\pi_1(Y_2(n,c\,n^{-1/2}))\ne 1]\to1$ as $n\to\infty$. (Known: nontrivial a.a.s. for $p\le n^{-1/2-\varepsilon}$ [BHK]; trivial a.a.s. for $p\ge c\,n^{-1/2}$ with $c>(27/256)^{1/2}\approx0.325$ [Luria--Peled].)
-- source:
--   QED open problem QED-E160, https://floration.github.io/QED/#QED-E160

import Mathlib
import Definitions.hex_b3.hex_b9.Def_QED_E160

namespace OpenProblems.QEDE160
theorem claim : Claim := by sorry
end OpenProblems.QEDE160
