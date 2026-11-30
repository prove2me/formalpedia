-- Prove2me | Theorems.hex_9e.hex_d3.Thm_OpenProblems_QEDE182_claim
-- name    : OpenProblems.QEDE182.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:46:29.424644+00:00
-- url     : https://prove2.me/theorems/9ed316a4-6afd-4a7b-93cd-7878cf19ed53
-- title:
--   Can 3x3 matrices be multiplied with 22 multiplications over the complex numbers?
-- statement:
--   Let $T=\langle3,3,3\rangle\in(\mathbb C^9)^{\otimes3}$ be the $3\times3$ matrix multiplication tensor and $R_{\mathbb C}(T)$ its tensor rank; known $19\le R_{\mathbb C}(T)\le23$. Is $R_{\mathbb C}(T)\le22$, i.e. do there exist $A_i,B_i,C_i\in M_3(\mathbb C)$, $i=1,\dots,22$, with $XY=\sum_{i=1}^{22}\operatorname{tr}(A_iX)\operatorname{tr}(B_iY)\,C_i$ for all $X,Y\in M_3(\mathbb C)$? (Partial target: prove $R_{\mathbb C}(T)\ge20$.)
-- source:
--   QED open problem QED-E182, https://floration.github.io/QED/#QED-E182

import Mathlib
import Definitions.hex_aa.hex_9a.Def_QED_E182

namespace OpenProblems.QEDE182
theorem claim : Claim := by sorry
end OpenProblems.QEDE182
