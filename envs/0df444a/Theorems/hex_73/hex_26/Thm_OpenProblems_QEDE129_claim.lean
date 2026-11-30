-- Prove2me | Theorems.hex_73.hex_26.Thm_OpenProblems_QEDE129_claim
-- name    : OpenProblems.QEDE129.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:01.611057+00:00
-- url     : https://prove2.me/theorems/732635a0-7f5d-4247-84b7-468cc48ec034
-- title:
--   The centred maximal function diminishes variation
-- statement:
--   For locally integrable $f:\mathbb{R}\to\mathbb{R}$ let $Mf(x)=\sup_{r>0}\frac{1}{2r}\int_{x-r}^{x+r}|f(y)|\,dy$. Prove or disprove: for every $f$ of bounded variation, $\operatorname{Var}(Mf)\le\operatorname{Var}(f)$, where $\operatorname{Var}(f)$ is the essential variation (variation of the best normalized representative) and $\operatorname{Var}(Mf)$ is the pointwise variation of the everywhere-defined function $Mf$. Discrete companion (also open; a separate statement, not part of the main claim): for finitely supported $f:\mathbb{Z}\to\mathbb{R}$ with $Mf(n)=\sup_{r\in\mathbb{N}_0}\frac{1}{2r+1}\sum_{|k|\le r}|f(n+k)|$, prove $\sum_{n}|Mf(n+1)-Mf(n)|\le\sum_n|f(n+1)-f(n)|$. The constant 1 cannot be improved.
-- source:
--   QED open problem QED-E129, https://floration.github.io/QED/#QED-E129

import Mathlib
import Definitions.hex_6f.hex_e5.Def_QED_E129

namespace OpenProblems.QEDE129
theorem claim : Claim := by sorry
end OpenProblems.QEDE129
