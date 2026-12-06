-- Prove2me | Theorems.hex_c7.hex_da.Thm_OpenProblems_QEDE018_claim
-- name    : OpenProblems.QEDE018.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:55:42.914836+00:00
-- url     : https://prove2.me/theorems/c7da843c-07c6-4809-8dc6-ee88409dad6e
-- title:
--   Random Wang tiles
-- statement:
--   Let $T_1,\dots,T_n$ be i.i.d. Wang tiles, each with its four edge colours i.i.d. uniform in $[c]$ and no rotations allowed. Let $n=\lfloor\lambda c^2\rfloor$ and $c\to\infty$. Prove or disprove: $F(\lambda)=\lim_{c\to\infty}\Pr(\{T_i\}\text{ tiles }\mathbb Z^2)$ exists for every $\lambda>0$, and $\lambda_c=\inf\{\lambda:F(\lambda)=1\}=1$, i.e. $F(\lambda)=1$ for $\lambda>1$ and $F(\lambda)<1$ for $0<\lambda<1$ (as the first-moment heuristic suggests). Further goal: determine $F$ on $(0,\lambda_c)$.
-- source:
--   QED open problem QED-E018, https://floration.github.io/QED/#QED-E018

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018

namespace OpenProblems.QEDE018
theorem claim : Claim := by sorry
end OpenProblems.QEDE018
