-- Prove2me | Theorems.hex_d7.hex_74.Thm_OpenProblems_QEDM128_claim
-- name    : OpenProblems.QEDM128.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:27.022639+00:00
-- url     : https://prove2.me/theorems/d774b738-d89a-54ee-9e49-0c8fa7ef7c7d
-- title:
--   Monochromatic rectangles in low-rank Boolean matrices: beating 2^{-sqrt r}
-- statement:
--   Do there exist constants $c<1/2$ and $C>0$ such that for all $m,n\ge1$ and every $M\in\{0,1\}^{m\times n}$ with $r=\operatorname{rank}_{\mathbb R}(M)\ge1$ there are $A\subseteq[m]$, $B\subseteq[n]$, $b\in\{0,1\}$ with $M_{ij}=b$ for all $(i,j)\in A\times B$ and $|A||B|\ge mn\,2^{-Cr^{c}}$? (By the Nisan--Wigderson/Lovett recursion this is equivalent, up to constants, to $D(M)=O(\operatorname{rank}(M)^{c})$ for all Boolean $M$.)
-- source:
--   QED open problem QED-M128, https://floration.github.io/QED/#QED-M128

import Mathlib
import Definitions.hex_01.hex_ae.Def_QED_M128

namespace OpenProblems.QEDM128
theorem claim : Claim := by sorry
end OpenProblems.QEDM128
