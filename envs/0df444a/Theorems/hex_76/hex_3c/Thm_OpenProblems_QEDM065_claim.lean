-- Prove2me | Theorems.hex_76.hex_3c.Thm_OpenProblems_QEDM065_claim
-- name    : OpenProblems.QEDM065.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:16.919119+00:00
-- url     : https://prove2.me/theorems/763c3c7d-93e1-44b2-9abe-9ef9210f5699
-- title:
--   An explicit, checkable counterexample to Hadwiger's conjecture
-- statement:
--   For a finite graph $G$ let $h(G)=\max\{t: K_t\preceq G\}$ be its Hadwiger number and $\chi(G)$ its chromatic number. Exhibit an explicit graph $G$ with $|V(G)|<10^6$ and $h(G)<\chi(G)$, with a complete proof of both bounds that can be checked (by hand or by a computer computation of feasible size). Sufficient route (Cambie): an explicit $G$ with $\alpha(G)\le2$, $|V(G)|=4t-1$ and no connected matching of size $t$ (a matching whose edges are pairwise joined by an edge of $G$) violates Hadwiger's conjecture. Board target (the Lean Claim): existence of such a $G$ on fewer than $10^6$ vertices; that the certificate be feasible to check is an editorial requirement for the write-up, not part of the Lean claim.
-- source:
--   QED open problem QED-M065, https://floration.github.io/QED/#QED-M065

import Mathlib
import Definitions.hex_d6.hex_be.Def_QED_M065

namespace OpenProblems.QEDM065
theorem claim : Claim := by sorry
end OpenProblems.QEDM065
