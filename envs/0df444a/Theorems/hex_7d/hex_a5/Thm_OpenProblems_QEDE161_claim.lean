-- Prove2me | Theorems.hex_7d.hex_a5.Thm_OpenProblems_QEDE161_claim
-- name    : OpenProblems.QEDE161.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:48:09.887926+00:00
-- url     : https://prove2.me/theorems/7da5aac0-2812-4e2f-9e45-f5a2265f6cb6
-- title:
--   Super-exponential anticoncentration of the random ±1 permanent at zero
-- statement:
--   Let $p_n=2^{-n^2}\,\#\{M\in\{\pm1\}^{n\times n}:\operatorname{per}M=0\}$, where $\operatorname{per}M=\sum_{\pi\in S_n}\prod_{i=1}^n M_{i\pi(i)}$. Prove or disprove: for every $C>0$ there is $N$ such that $p_n\le e^{-Cn}$ for all $n\ge N$ (equivalently $\tfrac1n\log p_n\to-\infty$, with $\log 0=-\infty$). Known: $p_n\le e^{-cn}$ for some absolute $c>0$.
-- source:
--   QED open problem QED-E161, https://floration.github.io/QED/#QED-E161

import Mathlib
import Definitions.hex_14.hex_28.Def_QED_E161

namespace OpenProblems.QEDE161
theorem claim : Claim := by sorry
end OpenProblems.QEDE161
