-- Prove2me | Theorems.hex_ae.hex_90.Thm_OpenProblems_QEDM019_claim
-- name    : OpenProblems.QEDM019.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:17:01.760684+00:00
-- url     : https://prove2.me/theorems/ae907e15-3ced-43fd-977f-74116926926a
-- title:
--   Codes avoiding square distances
-- statement:
--   Let $A(n)=\max\{|C|: C\subseteq\{0,1\}^n,\ d_H(x,y)\notin\{1,4,9,16,\dots\}\ \forall x\ne y\in C\}$. Decide whether $A(n)=2^{o(n)}$. More precisely, determine $\liminf_n\frac1n\log_2A(n)$ and $\limsup_n\frac1n\log_2A(n)$ (in particular whether they are equal). Board target (the Lean Claim): $A(n)=2^{o(n)}$; the exact liminf and limsup of the rate are further questions.
-- source:
--   QED open problem QED-M019, https://floration.github.io/QED/#QED-M019

import Mathlib
import Definitions.hex_cd.hex_61.Def_QED_M019

namespace OpenProblems.QEDM019
theorem claim : Claim := by sorry
end OpenProblems.QEDM019
