-- Prove2me | Theorems.hex_c4.hex_8d.Thm_OpenProblems_QEDE142_claim
-- name    : OpenProblems.QEDE142.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:08.060462+00:00
-- url     : https://prove2.me/theorems/c48d45cd-c712-4fa5-b52d-dcd3a5069e6f
-- title:
--   Three mutually orthogonal Latin squares of order 10
-- statement:
--   Let $N(n)$ be the maximum number of pairwise orthogonal Latin squares of order $n$. Decide whether $N(10)\ge 3$, i.e. whether there exist $L_1,L_2,L_3:[10]\times[10]\to[10]$, each a Latin square, such that for every $a\ne b$ the map $(i,j)\mapsto (L_a(i,j),L_b(i,j))$ is a bijection $[10]^2\to[10]^2$.
-- source:
--   QED open problem QED-E142, https://floration.github.io/QED/#QED-E142

import Mathlib
import Definitions.hex_64.hex_5d.Def_QED_E142

namespace OpenProblems.QEDE142
theorem claim : Claim := by sorry
end OpenProblems.QEDE142
