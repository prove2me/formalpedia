-- Prove2me | Theorems.hex_b6.hex_07.Thm_OpenProblems_QEDE166_claim
-- name    : OpenProblems.QEDE166.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:47:44.334693+00:00
-- url     : https://prove2.me/theorems/b60769af-514e-49b1-9f8f-43d138ba4d50
-- title:
--   Does the cubic-residue graph on 127 vertices force a monochromatic triangle?
-- statement:
--   Let $G_{127}$ be the Cayley graph on $\mathbb Z_{127}$ with connection set $C=\{x^3: x\in\mathbb Z_{127}^{*}\}$ (a subgroup of order $42$ containing $-1$, so $G_{127}$ is a $42$-regular simple graph; it is $K_4$-free). Decide whether $G_{127}\to(3,3)^e$, i.e. whether every map $c:E(G_{127})\to\{0,1\}$ admits a triangle of $G_{127}$ whose three edges have the same colour. (Known: $21\le F_e(3,3;4)\le 786$; a positive answer gives $F_e(3,3;4)\le 127$.)
-- source:
--   QED open problem QED-E166, https://floration.github.io/QED/#QED-E166

import Mathlib
import Definitions.hex_78.hex_d9.Def_QED_E166

namespace OpenProblems.QEDE166
theorem claim : Claim := by sorry
end OpenProblems.QEDE166
