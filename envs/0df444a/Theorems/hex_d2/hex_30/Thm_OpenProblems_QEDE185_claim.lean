-- Prove2me | Theorems.hex_d2.hex_30.Thm_OpenProblems_QEDE185_claim
-- name    : OpenProblems.QEDE185.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:46:28.739482+00:00
-- url     : https://prove2.me/theorems/d230ec5c-1a09-4745-99c0-760a0338cd22
-- title:
--   Dimension-free weak (1,1) bound for the ball maximal function
-- statement:
--   For $d\ge1$ and $f\in L^1(\mathbb R^d)$ let $Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f|$, with $B(x,r)$ the Euclidean ball. Let $C_d$ be the least constant such that $|\{x: Mf(x)>\lambda\}|\le C_d\,\lambda^{-1}\|f\|_{L^1(\mathbb R^d)}$ for all $f\in L^1(\mathbb R^d)$ and $\lambda>0$. Decide whether $\sup_{d\ge1}C_d<\infty$.
-- source:
--   QED open problem QED-E185, https://floration.github.io/QED/#QED-E185

import Mathlib
import Definitions.hex_80.hex_65.Def_QED_E185

namespace OpenProblems.QEDE185
theorem claim : Claim := by sorry
end OpenProblems.QEDE185
