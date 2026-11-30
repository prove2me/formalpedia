-- Prove2me | Theorems.hex_b4.hex_3f.Thm_OpenProblems_QEDE208_claim
-- name    : OpenProblems.QEDE208.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:44:48.751678+00:00
-- url     : https://prove2.me/theorems/b43f2fd4-71a3-5821-b616-b1d4cc3c76e1
-- title:
--   The centre column of Rule 30 is never periodic
-- statement:
--   Let $x_0:\mathbb{Z}\to\{0,1\}$ with $x_0(0)=1$ and $x_0(j)=0$ for $j\ne0$, and $x_{t+1}(j)=x_t(j-1)\oplus\big(x_t(j)\vee x_t(j+1)\big)$. Let $c_t=x_t(0)$. Prove that there are no $p\ge1$ and $T\ge0$ with $c_{t+p}=c_t$ for all $t\ge T$.
-- source:
--   QED open problem QED-E208, https://floration.github.io/QED/#QED-E208

import Mathlib
import Definitions.hex_c8.hex_e8.Def_QED_E208

namespace OpenProblems.QEDE208
theorem claim : Claim := by sorry
end OpenProblems.QEDE208
