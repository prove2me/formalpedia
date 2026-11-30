-- Prove2me | Theorems.hex_d1.hex_a4.Thm_OpenProblems_QEDE213_claim
-- name    : OpenProblems.QEDE213.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:51:33.851702+00:00
-- url     : https://prove2.me/theorems/d1a4bbe4-aa58-528f-b4ff-057565160d92
-- title:
--   Half of the binary digits of Champernowne's constant are 1
-- statement:
--   Let $C=\sum_{k\ge1}d_k10^{-k}$ where $d_1d_2d_3\ldots=123456789101112\ldots$ is the concatenation of the decimal representations of $1,2,3,\ldots$, and let $b_n=\lfloor 2^nC\rfloor\bmod 2$ for $n\ge1$. Prove that $\lim_{N\to\infty}\frac1N\#\{1\le n\le N:\ b_n=1\}=\frac12$.
-- source:
--   QED open problem QED-E213, https://floration.github.io/QED/#QED-E213

import Mathlib
import Definitions.hex_06.hex_7b.Def_QED_E213

namespace OpenProblems.QEDE213
theorem claim : Claim := by sorry
end OpenProblems.QEDE213
