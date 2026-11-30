-- Prove2me | Theorems.hex_97.hex_7d.Thm_OpenProblems_QEDE054_claim
-- name    : OpenProblems.QEDE054.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:31.035351+00:00
-- url     : https://prove2.me/theorems/977ddb17-b930-47f6-9529-18ecb07db517
-- title:
--   Is Grundy's game eventually periodic?
-- statement:
--   Let $g(0)=g(1)=g(2)=0$ and for $n\ge3$ let $g(n)=\operatorname{mex}\{g(a)\oplus g(b): a+b=n,\ 1\le a<b\}$, where $\oplus$ is bitwise XOR. Is $g$ eventually periodic, i.e. are there $N,p\ge1$ with $g(n+p)=g(n)$ for all $n\ge N$? (Weaker open question: is $g$ bounded?)
-- source:
--   QED open problem QED-E054, https://floration.github.io/QED/#QED-E054

import Mathlib
import Definitions.hex_e1.hex_4b.Def_QED_E054

namespace OpenProblems.QEDE054
theorem claim : Claim := by sorry
end OpenProblems.QEDE054
