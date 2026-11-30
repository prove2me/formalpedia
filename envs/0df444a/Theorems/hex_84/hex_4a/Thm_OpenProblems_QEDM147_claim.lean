-- Prove2me | Theorems.hex_84.hex_4a.Thm_OpenProblems_QEDM147_claim
-- name    : OpenProblems.QEDM147.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:39.119469+00:00
-- url     : https://prove2.me/theorems/844afc31-24dc-4364-8e7a-d6b094a00bf9
-- title:
--   Largest prime factor of p−1 in residue classes
-- statement:
--   Let $P(n)$ be the largest prime factor of $n$. Prove that for every fixed $q\ge2$ and every $a$ with $\gcd(a,q)=1$, $\#\{p\le x:\ P(p-1)\equiv a\ (\mathrm{mod}\ q)\}\sim\frac{\pi(x)}{\varphi(q)}$ as $x\to\infty$. The first open case is $q=4$, $a=1$: $\#\{p\le x: P(p-1)\equiv1\ (4)\}\sim\tfrac12\pi(x)$.
-- source:
--   QED open problem QED-M147, https://floration.github.io/QED/#QED-M147

import Mathlib
import Definitions.hex_1b.hex_fe.Def_QED_M147

namespace OpenProblems.QEDM147
theorem claim : Claim := by sorry
end OpenProblems.QEDM147
