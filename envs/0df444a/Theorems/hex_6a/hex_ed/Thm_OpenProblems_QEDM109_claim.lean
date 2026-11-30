-- Prove2me | Theorems.hex_6a.hex_ed.Thm_OpenProblems_QEDM109_claim
-- name    : OpenProblems.QEDM109.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:54:12.960006+00:00
-- url     : https://prove2.me/theorems/6aed144a-e6b7-4c1f-a9b3-d4349755992a
-- title:
--   Are random Cayley graphs of S_n expanders?
-- statement:
--   For $\sigma,\tau\in S_n$ let $H=\langle\sigma,\tau\rangle$ and $Pf(x)=\tfrac14\sum_{g\in\{\sigma^{\pm1},\tau^{\pm1}\}}f(xg)$ on $\ell^2(H)$, with second-largest eigenvalue $\lambda_2(\sigma,\tau)$ (largest eigenvalue on $\{f:\sum_x f(x)=0\}$). Prove or disprove: there is an absolute $\varepsilon>0$ such that, for $\sigma,\tau$ independent and uniform in $S_n$, $\Pr[\lambda_2(\sigma,\tau)\le 1-\varepsilon]\to1$ as $n\to\infty$.
-- source:
--   QED open problem QED-M109, https://floration.github.io/QED/#QED-M109

import Mathlib
import Definitions.hex_44.hex_59.Def_QED_M109

namespace OpenProblems.QEDM109
theorem claim : Claim := by sorry
end OpenProblems.QEDM109
