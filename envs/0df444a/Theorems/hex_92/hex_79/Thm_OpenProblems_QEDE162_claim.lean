-- Prove2me | Theorems.hex_92.hex_79.Thm_OpenProblems_QEDE162_claim
-- name    : OpenProblems.QEDE162.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:47:50.457603+00:00
-- url     : https://prove2.me/theorems/9279bdd5-16c7-4686-af81-248e4453f09d
-- title:
--   Is the Ramsey number R(5,5) equal to 43?
-- statement:
--   Determine $R(5,5)$, where $R(5,5)=\min\{n:\ \forall G \text{ on } n \text{ vertices},\ \omega(G)\ge5 \text{ or } \alpha(G)\ge5\}$. Known: $43\le R(5,5)\le 46$. Board claim: $R(5,5)=43$, i.e. every simple graph $G$ on $43$ vertices has $\omega(G)\ge5$ or $\alpha(G)\ge5$. (Determining the value exactly, whichever of 43--46 it is, also resolves the problem; an upper bound $\le 45$ is partial progress.)
-- source:
--   QED open problem QED-E162, https://floration.github.io/QED/#QED-E162

import Mathlib
import Definitions.hex_ca.hex_3d.Def_QED_E162

namespace OpenProblems.QEDE162
theorem claim : Claim := by sorry
end OpenProblems.QEDE162
