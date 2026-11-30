-- Prove2me | Theorems.hex_53.hex_41.Thm_OpenProblems_QEDE139_claim
-- name    : OpenProblems.QEDE139.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:23.580047+00:00
-- url     : https://prove2.me/theorems/534185b5-cf7b-58ed-91e7-6149e9bf4626
-- title:
--   Does the odd greedy algorithm always terminate?
-- statement:
--   For $x\in\mathbb Q\cap(0,1)$ with odd denominator, set $x_0=x$. While $x_k>0$, let $n_k$ be the least odd integer with $1/n_k\le x_k$ and set $x_{k+1}=x_k-1/n_k$. Prove or disprove: for every such $x$ there is a $k$ with $x_k=0$.
-- source:
--   QED open problem QED-E139, https://floration.github.io/QED/#QED-E139

import Mathlib
import Definitions.hex_2e.hex_c9.Def_QED_E139

namespace OpenProblems.QEDE139
theorem claim : Claim := by sorry
end OpenProblems.QEDE139
