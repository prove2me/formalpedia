-- Prove2me | Theorems.hex_d7.hex_e6.Thm_OpenProblems_QEDE200_claim
-- name    : OpenProblems.QEDE200.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:47:04.189657+00:00
-- url     : https://prove2.me/theorems/d7e647cd-155d-4934-9798-e92d9b3ea2c1
-- title:
--   Beat √2−1: the zero-rate threshold for adversarial bit deletions
-- statement:
--   For $x,y\in\{0,1\}^n$ let $\mathrm{LCS}(x,y)$ be the length of a longest common subsequence. Let $p^*$ be the supremum of $p\in[0,1]$ for which there is $R>0$ and, for infinitely many $n$, a code $C\subseteq\{0,1\}^n$ with $|C|\ge 2^{Rn}$ and $\mathrm{LCS}(x,y)<(1-p)n$ for all distinct $x,y\in C$. It is known that $\sqrt2-1\le p^*<1/2$. Determine whether $p^*>\sqrt2-1$.
-- source:
--   QED open problem QED-E200, https://floration.github.io/QED/#QED-E200

import Mathlib
import Definitions.hex_bd.hex_de.Def_QED_E200

namespace OpenProblems.QEDE200
theorem claim : Claim := by sorry
end OpenProblems.QEDE200
