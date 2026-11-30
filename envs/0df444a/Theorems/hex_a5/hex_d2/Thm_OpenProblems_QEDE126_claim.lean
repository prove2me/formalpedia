-- Prove2me | Theorems.hex_a5.hex_d2.Thm_OpenProblems_QEDE126_claim
-- name    : OpenProblems.QEDE126.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:57.407883+00:00
-- url     : https://prove2.me/theorems/a5d27794-d2c0-4318-bd06-570094e626f4
-- title:
--   A regular language of generalized star height two
-- statement:
--   Generalized regular expressions over a finite alphabet $\Sigma$ are built from $\emptyset,\{\varepsilon\},a\ (a\in\Sigma)$ by $E\cup F$, $EF$, $\Sigma^*\setminus E$ and $E^*$, with height $h(E^*)=1+h(E)$, $h$ of atoms $=0$, and $h$ of the other operations the maximum of the arguments' heights. For regular $L\subseteq\Sigma^*$ let $h_\Sigma(L)=\min\{h(E):\mathcal L(E)=L\}$. Decide whether there exist a finite $\Sigma$ and a regular $L\subseteq\Sigma^*$ with $h_\Sigma(L)\ge2$; equivalently, whether $h_\Sigma(L)\le1$ for every regular $L$. Either answer solves the problem.
-- source:
--   QED open problem QED-E126, https://floration.github.io/QED/#QED-E126

import Mathlib
import Definitions.hex_4b.hex_c9.Def_QED_E126

namespace OpenProblems.QEDE126
theorem claim : Claim := by sorry
end OpenProblems.QEDE126
